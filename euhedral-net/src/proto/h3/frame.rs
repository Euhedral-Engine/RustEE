//! RFC 9114 HTTP/3 binary frame and RFC 9000 variable-length integer codec.
//!
//! [`H3FrameParser`] is incremental and 1-byte split-invariant: it extracts `DATA` and `HEADERS`
//! payload slices zero-copy from [`Piece`], streams `DATA` payloads without buffering whole bodies,
//! immediately rejects HTTP/2 reserved frame types (`0x02`, `0x06`, `0x08`, `0x09`) with
//! `H3_FRAME_UNEXPECTED`, skips unknown and GREASE (`0x1f * N + 0x21`) frames without buffering,
//! and strictly validates `SETTINGS` payloads (refusing forbidden HTTP/2 setting IDs and duplicate
//! setting IDs with `H3_SETTINGS_ERROR`).
//!
//! [`H3FrameEncoder`] writes frame type/length varints and control payloads into reusable
//! `BytesMut` scratch and appends payload [`Piece`]s / [`PieceChain`]s zero-copy.

use std::error::Error;
use std::fmt;

use bytes::{BufMut, BytesMut};
use quinn_proto::VarInt;

use crate::error::ProtocolError;
use crate::piece::{BufferPool, Piece, PieceChain};

/// Largest valid RFC 9000 variable-length integer (`2^62 - 1`).
pub const MAX_VARINT: u64 = (1u64 << 62) - 1;

/// Default maximum `HEADERS` / `PUSH_PROMISE` frame payload bytes.
pub const DEFAULT_MAX_HEADERS_FRAME_BYTES: usize = 64 * 1024;

/// Default maximum control frame (`SETTINGS`, `GOAWAY`, `CANCEL_PUSH`, `MAX_PUSH_ID`) bytes.
pub const DEFAULT_MAX_CONTROL_FRAME_BYTES: usize = 16 * 1024;

/// Default maximum skipped unknown/GREASE frame payload length.
pub const DEFAULT_MAX_UNKNOWN_FRAME_BYTES: u64 = 64 * 1024;

/// Returns the encoded byte length (`1`, `2`, `4`, or `8`) of an RFC 9000 variable-length integer,
/// or `None` if `value > MAX_VARINT`.
#[inline]
pub const fn varint_len(value: u64) -> Option<usize> {
    if value < (1u64 << 6) {
        Some(1)
    } else if value < (1u64 << 14) {
        Some(2)
    } else if value < (1u64 << 30) {
        Some(4)
    } else if value <= MAX_VARINT {
        Some(8)
    } else {
        None
    }
}

/// Encodes `value` as an RFC 9000 variable-length integer into `dst`, returning bytes written.
pub fn encode_varint(value: u64, dst: &mut Vec<u8>) -> Result<usize, H3FrameEncodeError> {
    if value < (1u64 << 6) {
        dst.push(value as u8);
        Ok(1)
    } else if value < (1u64 << 14) {
        let bytes = ((value as u16) | 0x4000).to_be_bytes();
        dst.extend_from_slice(&bytes);
        Ok(2)
    } else if value < (1u64 << 30) {
        let bytes = ((value as u32) | 0x8000_0000).to_be_bytes();
        dst.extend_from_slice(&bytes);
        Ok(4)
    } else if value <= MAX_VARINT {
        let bytes = (value | 0xc000_0000_0000_0000).to_be_bytes();
        dst.extend_from_slice(&bytes);
        Ok(8)
    } else {
        Err(H3FrameEncodeError::VarIntOutOfRange(value))
    }
}

/// Encodes `value` as an RFC 9000 variable-length integer into a [`BytesMut`].
pub fn encode_varint_mut(value: u64, dst: &mut BytesMut) -> Result<usize, H3FrameEncodeError> {
    if value < (1u64 << 6) {
        dst.put_u8(value as u8);
        Ok(1)
    } else if value < (1u64 << 14) {
        dst.put_u16((value as u16) | 0x4000);
        Ok(2)
    } else if value < (1u64 << 30) {
        dst.put_u32((value as u32) | 0x8000_0000);
        Ok(4)
    } else if value <= MAX_VARINT {
        dst.put_u64(value | 0xc000_0000_0000_0000);
        Ok(8)
    } else {
        Err(H3FrameEncodeError::VarIntOutOfRange(value))
    }
}

/// Decodes an RFC 9000 variable-length integer from `src`, returning `Some((value, bytes_used))`
/// or `None` when `src` does not yet hold all bytes of the integer.
#[inline]
pub fn decode_varint(src: &[u8]) -> Option<(u64, usize)> {
    let &first = src.first()?;
    let len = 1usize << (first >> 6);
    if src.len() < len {
        return None;
    }
    let val = match len {
        1 => u64::from(first & 0x3f),
        2 => u64::from(u16::from_be_bytes([first & 0x3f, src[1]])),
        4 => u64::from(u32::from_be_bytes([first & 0x3f, src[1], src[2], src[3]])),
        8 => u64::from_be_bytes([
            first & 0x3f,
            src[1],
            src[2],
            src[3],
            src[4],
            src[5],
            src[6],
            src[7],
        ]),
        _ => unreachable!("2-bit prefix yields length 1, 2, 4, or 8"),
    };
    Some((val, len))
}

/// Byte-by-byte incremental RFC 9000 variable-length integer decoder for split-invariant streams.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VarIntDecoder {
    buf: [u8; 8],
    filled: usize,
    expected: usize,
}

impl VarIntDecoder {
    /// Creates an empty decoder ready for the first byte of a varint.
    #[inline]
    pub const fn new() -> Self {
        Self {
            buf: [0u8; 8],
            filled: 0,
            expected: 0,
        }
    }

    /// Returns `true` when zero bytes of a partial varint are currently buffered.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.filled == 0
    }

    /// Resets the decoder to empty.
    #[inline]
    pub fn reset(&mut self) {
        self.filled = 0;
        self.expected = 0;
    }

    /// Feeds one wire byte and returns `Some(value)` once the varint completes (automatically
    /// resetting for the next varint).
    #[inline]
    pub fn feed_byte(&mut self, byte: u8) -> Option<u64> {
        if self.filled == 0 {
            self.expected = 1usize << (byte >> 6);
        }
        self.buf[self.filled] = byte;
        self.filled += 1;
        if self.filled < self.expected {
            return None;
        }
        let expected = self.expected;
        let (val, _) = decode_varint(&self.buf[..expected]).expect("expected bytes present");
        self.reset();
        Some(val)
    }
}

/// Standard RFC 9114 section 7.2 HTTP/3 frame types.
#[repr(u64)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H3FrameType {
    Data = 0x00,
    Headers = 0x01,
    CancelPush = 0x03,
    Settings = 0x04,
    PushPromise = 0x05,
    GoAway = 0x07,
    MaxPushId = 0x0d,
}

impl H3FrameType {
    /// Decodes a standard RFC 9114 [`H3FrameType`] from its wire varint value.
    #[inline]
    pub const fn from_u64(raw: u64) -> Option<Self> {
        match raw {
            0x00 => Some(Self::Data),
            0x01 => Some(Self::Headers),
            0x03 => Some(Self::CancelPush),
            0x04 => Some(Self::Settings),
            0x05 => Some(Self::PushPromise),
            0x07 => Some(Self::GoAway),
            0x0d => Some(Self::MaxPushId),
            _ => None,
        }
    }
}

/// Returns `true` for HTTP/2 frame types explicitly reserved/forbidden in HTTP/3 (RFC 9114
/// section 7.2.8: `PRIORITY=0x02`, `PING=0x06`, `WINDOW_UPDATE=0x08`, `CONTINUATION=0x09`).
#[inline]
pub const fn is_reserved_h2_frame_type(frame_type: u64) -> bool {
    matches!(frame_type, 0x02 | 0x06 | 0x08 | 0x09)
}

/// Returns `true` when `id` matches the RFC 9114 GREASE pattern `0x1f * N + 0x21`.
#[inline]
pub const fn is_grease_id(id: u64) -> bool {
    id >= 0x21 && (id - 0x21).is_multiple_of(0x1f)
}

/// Standard RFC 9114 section 6.2 unidirectional stream type identifiers.
#[repr(u64)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H3UniStreamType {
    Control = 0x00,
    Push = 0x01,
    QpackEncoder = 0x02,
    QpackDecoder = 0x03,
}

impl H3UniStreamType {
    /// Decodes a standard RFC 9114 [`H3UniStreamType`] from its wire varint value.
    #[inline]
    pub const fn from_u64(raw: u64) -> Option<Self> {
        match raw {
            0x00 => Some(Self::Control),
            0x01 => Some(Self::Push),
            0x02 => Some(Self::QpackEncoder),
            0x03 => Some(Self::QpackDecoder),
            _ => None,
        }
    }
}

/// Standard RFC 9114 / RFC 9204 HTTP/3 `SETTINGS` parameter identifiers.
#[repr(u64)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H3SettingId {
    QpackMaxTableCapacity = 0x01,
    MaxFieldSectionSize = 0x06,
    QpackBlockedStreams = 0x07,
}

impl H3SettingId {
    /// Decodes a standard HTTP/3 [`H3SettingId`] from its wire varint value.
    #[inline]
    pub const fn from_u64(raw: u64) -> Option<Self> {
        match raw {
            0x01 => Some(Self::QpackMaxTableCapacity),
            0x06 => Some(Self::MaxFieldSectionSize),
            0x07 => Some(Self::QpackBlockedStreams),
            _ => None,
        }
    }
}

/// Returns `true` for HTTP/2 setting identifiers forbidden in HTTP/3 (RFC 9114 section 7.2.4.1:
/// `0x00`, `0x02`, `0x03`, `0x04`, `0x05`).
#[inline]
pub const fn is_forbidden_h2_setting_id(id: u64) -> bool {
    matches!(id, 0x00 | 0x02 | 0x03 | 0x04 | 0x05)
}

/// RFC 9114 section 8.1 and RFC 9204 section 8 HTTP/3 and QPACK 64-bit wire error codes.
#[repr(u64)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum H3ErrorCode {
    NoError = 0x0100,
    GeneralProtocolError = 0x0101,
    InternalError = 0x0102,
    StreamCreationError = 0x0103,
    ClosedCriticalStream = 0x0104,
    FrameUnexpected = 0x0105,
    FrameError = 0x0106,
    ExcessiveLoad = 0x0107,
    IdError = 0x0108,
    SettingsError = 0x0109,
    MissingSettings = 0x010a,
    RequestRejected = 0x010b,
    RequestCanceled = 0x010c,
    RequestIncomplete = 0x010d,
    MessageError = 0x010e,
    ConnectError = 0x010f,
    VersionFallback = 0x0110,
    QpackDecompressionFailed = 0x0200,
    QpackEncoderStreamError = 0x0201,
    QpackDecoderStreamError = 0x0202,
}

impl H3ErrorCode {
    /// Decodes a standard RFC 9114 / RFC 9204 [`H3ErrorCode`] from its wire `u64` value.
    #[inline]
    pub const fn from_u64(raw: u64) -> Option<Self> {
        match raw {
            0x0100 => Some(Self::NoError),
            0x0101 => Some(Self::GeneralProtocolError),
            0x0102 => Some(Self::InternalError),
            0x0103 => Some(Self::StreamCreationError),
            0x0104 => Some(Self::ClosedCriticalStream),
            0x0105 => Some(Self::FrameUnexpected),
            0x0106 => Some(Self::FrameError),
            0x0107 => Some(Self::ExcessiveLoad),
            0x0108 => Some(Self::IdError),
            0x0109 => Some(Self::SettingsError),
            0x010a => Some(Self::MissingSettings),
            0x010b => Some(Self::RequestRejected),
            0x010c => Some(Self::RequestCanceled),
            0x010d => Some(Self::RequestIncomplete),
            0x010e => Some(Self::MessageError),
            0x010f => Some(Self::ConnectError),
            0x0110 => Some(Self::VersionFallback),
            0x0200 => Some(Self::QpackDecompressionFailed),
            0x0201 => Some(Self::QpackEncoderStreamError),
            0x0202 => Some(Self::QpackDecoderStreamError),
            _ => None,
        }
    }

    /// Converts this HTTP/3 error code into a [`quinn_proto::VarInt`].
    #[inline]
    pub const fn to_varint(self) -> VarInt {
        VarInt::from_u32(self as u32)
    }

    /// Converts this HTTP/3 wire error code into a crate-level [`ProtocolError`].
    #[inline]
    pub const fn to_protocol_error(self) -> ProtocolError {
        match self {
            Self::NoError => ProtocolError::NoError,
            Self::GeneralProtocolError => ProtocolError::ProtocolViolation,
            Self::InternalError => ProtocolError::InternalError,
            Self::StreamCreationError => ProtocolError::StreamCreationError,
            Self::ClosedCriticalStream => ProtocolError::ClosedCriticalStream,
            Self::FrameUnexpected => ProtocolError::FrameUnexpected,
            Self::FrameError => ProtocolError::FrameSizeError,
            Self::ExcessiveLoad => ProtocolError::EnhanceYourCalm,
            Self::IdError => ProtocolError::IdError,
            Self::SettingsError => ProtocolError::SettingsError,
            Self::MissingSettings => ProtocolError::MissingSettings,
            Self::RequestRejected => ProtocolError::RefusedStream,
            Self::RequestCanceled => ProtocolError::Canceled,
            Self::RequestIncomplete => ProtocolError::RequestIncomplete,
            Self::MessageError => ProtocolError::MessageError,
            Self::ConnectError => ProtocolError::ConnectError,
            Self::VersionFallback => ProtocolError::Http11Required,
            Self::QpackDecompressionFailed
            | Self::QpackEncoderStreamError
            | Self::QpackDecoderStreamError => ProtocolError::CompressionError,
        }
    }

    /// Maps a crate-level [`ProtocolError`] to its RFC 9114 [`H3ErrorCode`].
    #[inline]
    pub const fn from_protocol_error(err: ProtocolError) -> Self {
        match Self::from_u64(err.h3_code()) {
            Some(code) => code,
            None => Self::GeneralProtocolError,
        }
    }
}

impl fmt::Display for H3ErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}(0x{:04x})", *self as u64)
    }
}

impl Error for H3ErrorCode {}

/// Decoded and validated HTTP/3 `SETTINGS` values (RFC 9114 section 7.2.4 + RFC 9204 section 5).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct H3Settings {
    /// `SETTINGS_QPACK_MAX_TABLE_CAPACITY` (`0x01`, default `0`).
    pub qpack_max_table_capacity: u64,
    /// `SETTINGS_MAX_FIELD_SECTION_SIZE` (`0x06`, default unlimited / `None`).
    pub max_field_section_size: Option<u64>,
    /// `SETTINGS_QPACK_BLOCKED_STREAMS` (`0x07`, default `0`).
    pub qpack_blocked_streams: u64,
}

/// A decoded HTTP/3 frame or streaming `DATA` chunk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum H3Frame {
    /// A zero-copy slice of a `DATA` (`0x00`) frame payload (`frame_remaining` bytes remain in
    /// the current `DATA` frame after this slice).
    Data { data: Piece, frame_remaining: u64 },
    /// Complete `HEADERS` (`0x01`) encoded field section.
    Headers(Piece),
    /// `CANCEL_PUSH` (`0x03`) carrying `push_id`.
    CancelPush(u64),
    /// Validated `SETTINGS` (`0x04`) payload.
    Settings(H3Settings),
    /// `PUSH_PROMISE` (`0x05`) carrying `push_id` and encoded field section.
    PushPromise { push_id: u64, header_block: Piece },
    /// `GOAWAY` (`0x07`) carrying stream/push ID.
    GoAway(u64),
    /// `MAX_PUSH_ID` (`0x0d`) carrying max push ID.
    MaxPushId(u64),
    /// Unknown or GREASE extension frame skipped cleanly without buffering payload bytes.
    Unknown { frame_type: u64, length: u64 },
}

/// Configuration validation error for [`H3FrameParserConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H3FrameConfigError {
    ZeroMaxHeadersFrameBytes,
    ZeroMaxControlFrameBytes,
}

impl fmt::Display for H3FrameConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroMaxHeadersFrameBytes => {
                f.write_str("max_headers_frame_bytes must be > 0, got 0")
            }
            Self::ZeroMaxControlFrameBytes => {
                f.write_str("max_control_frame_bytes must be > 0, got 0")
            }
        }
    }
}

impl Error for H3FrameConfigError {}

/// Caller-configurable bounds for [`H3FrameParser`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H3FrameParserConfig {
    /// Maximum accepted `HEADERS` or `PUSH_PROMISE` frame payload length in bytes.
    pub max_headers_frame_bytes: usize,
    /// Maximum accepted control frame (`SETTINGS`, `GOAWAY`, etc.) payload length in bytes.
    pub max_control_frame_bytes: usize,
    /// Maximum accepted unknown / GREASE frame payload length to skip.
    pub max_unknown_frame_bytes: u64,
}

impl Default for H3FrameParserConfig {
    fn default() -> Self {
        Self {
            max_headers_frame_bytes: DEFAULT_MAX_HEADERS_FRAME_BYTES,
            max_control_frame_bytes: DEFAULT_MAX_CONTROL_FRAME_BYTES,
            max_unknown_frame_bytes: DEFAULT_MAX_UNKNOWN_FRAME_BYTES,
        }
    }
}

impl H3FrameParserConfig {
    /// Validates all configuration bounds at entry.
    pub fn validate(&self) -> Result<(), H3FrameConfigError> {
        if self.max_headers_frame_bytes == 0 {
            return Err(H3FrameConfigError::ZeroMaxHeadersFrameBytes);
        }
        if self.max_control_frame_bytes == 0 {
            return Err(H3FrameConfigError::ZeroMaxControlFrameBytes);
        }
        Ok(())
    }
}

/// Specific reason [`H3FrameParser`] rejected a frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H3FrameParseErrorKind {
    /// Reserved HTTP/2 frame type (`0x02`, `0x06`, `0x08`, `0x09`) received on HTTP/3 stream.
    ReservedH2FrameType(u64),
    /// Forbidden HTTP/2 setting identifier (`0x00`, `0x02..=0x05`) received in `SETTINGS`.
    ForbiddenH2SettingId(u64),
    /// Duplicate setting identifier received in a single `SETTINGS` frame.
    DuplicateSettingId(u64),
    /// Malformed or truncated frame payload.
    MalformedPayload,
    /// Frame payload exceeded configured size budget.
    FrameTooLarge { frame_type: u64, length: u64 },
    /// Stream reached FIN mid-varint or mid-frame payload.
    TruncatedAtEof,
}

/// Error returned by [`H3FrameParser`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H3FrameParseError {
    pub code: H3ErrorCode,
    pub kind: H3FrameParseErrorKind,
}

impl H3FrameParseError {
    #[inline]
    const fn new(code: H3ErrorCode, kind: H3FrameParseErrorKind) -> Self {
        Self { code, kind }
    }
}

impl fmt::Display for H3FrameParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "H3 frame error ({}): {:?}", self.code, self.kind)
    }
}

impl Error for H3FrameParseError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParserState {
    ReadingType,
    ReadingLength {
        frame_type: u64,
    },
    StreamingData {
        remaining: u64,
    },
    ReadingPayload {
        frame_type: u64,
        remaining: usize,
    },
    SkippingUnknown {
        frame_type: u64,
        total: u64,
        remaining: u64,
    },
    Failed(H3FrameParseError),
}

/// Incremental, 1-byte split-invariant, zero-copy RFC 9114 HTTP/3 frame parser.
#[derive(Debug)]
pub struct H3FrameParser {
    config: H3FrameParserConfig,
    pending: PieceChain,
    varint: VarIntDecoder,
    payload_buf: BytesMut,
    state: ParserState,
    bytes_consumed: u64,
}

impl H3FrameParser {
    /// Constructs a new parser after validating `config`.
    pub fn new(config: H3FrameParserConfig) -> Result<Self, H3FrameConfigError> {
        config.validate()?;
        Ok(Self {
            config,
            pending: PieceChain::empty(),
            varint: VarIntDecoder::new(),
            payload_buf: BytesMut::new(),
            state: ParserState::ReadingType,
            bytes_consumed: 0,
        })
    }

    /// Returns the exact number of wire bytes consumed so far.
    #[inline]
    pub const fn bytes_consumed(&self) -> u64 {
        self.bytes_consumed
    }

    /// Returns the number of unparsed bytes currently queued in the parser.
    #[inline]
    pub const fn pending_bytes(&self) -> usize {
        self.pending.len_bytes()
    }

    /// Appends an incoming wire [`Piece`] to the parser's pending queue.
    #[inline]
    pub fn push(&mut self, piece: Piece) {
        self.pending.push(piece);
    }

    /// Verifies that the parser is cleanly between frames when the underlying QUIC stream reaches
    /// FIN. Returns `H3_FRAME_ERROR` if a varint or frame payload was truncated.
    pub fn finish_eof(&mut self) -> Result<(), H3FrameParseError> {
        if let ParserState::Failed(err) = self.state {
            return Err(err);
        }
        if self.state == ParserState::ReadingType
            && self.varint.is_empty()
            && self.pending.is_empty()
        {
            return Ok(());
        }
        let err = H3FrameParseError::new(
            H3ErrorCode::FrameError,
            H3FrameParseErrorKind::TruncatedAtEof,
        );
        self.state = ParserState::Failed(err);
        Err(err)
    }

    /// Parses and returns the next [`H3Frame`] (or streaming `DATA` chunk), or `Ok(None)` when
    /// more input bytes are needed.
    pub fn next_frame(&mut self) -> Result<Option<H3Frame>, H3FrameParseError> {
        loop {
            match self.state {
                ParserState::Failed(err) => return Err(err),
                ParserState::ReadingType => {
                    let Some(frame_type) = self.read_varint_from_pending() else {
                        return Ok(None);
                    };
                    if is_reserved_h2_frame_type(frame_type) {
                        let err = H3FrameParseError::new(
                            H3ErrorCode::FrameUnexpected,
                            H3FrameParseErrorKind::ReservedH2FrameType(frame_type),
                        );
                        self.state = ParserState::Failed(err);
                        return Err(err);
                    }
                    self.state = ParserState::ReadingLength { frame_type };
                }
                ParserState::ReadingLength { frame_type } => {
                    let Some(length) = self.read_varint_from_pending() else {
                        return Ok(None);
                    };
                    match H3FrameType::from_u64(frame_type) {
                        Some(H3FrameType::Data) => {
                            if length == 0 {
                                self.state = ParserState::ReadingType;
                                return Ok(Some(H3Frame::Data {
                                    data: Piece::default(),
                                    frame_remaining: 0,
                                }));
                            }
                            self.state = ParserState::StreamingData { remaining: length };
                        }
                        Some(H3FrameType::Headers | H3FrameType::PushPromise) => {
                            if length > self.config.max_headers_frame_bytes as u64 {
                                let err = H3FrameParseError::new(
                                    H3ErrorCode::ExcessiveLoad,
                                    H3FrameParseErrorKind::FrameTooLarge { frame_type, length },
                                );
                                self.state = ParserState::Failed(err);
                                return Err(err);
                            }
                            if length == 0 {
                                self.state = ParserState::ReadingType;
                                let frame =
                                    self.decode_buffered_frame(frame_type, Piece::default())?;
                                return Ok(Some(frame));
                            }
                            self.state = ParserState::ReadingPayload {
                                frame_type,
                                remaining: length as usize,
                            };
                        }
                        Some(
                            H3FrameType::Settings
                            | H3FrameType::GoAway
                            | H3FrameType::CancelPush
                            | H3FrameType::MaxPushId,
                        ) => {
                            if length > self.config.max_control_frame_bytes as u64 {
                                let err = H3FrameParseError::new(
                                    H3ErrorCode::ExcessiveLoad,
                                    H3FrameParseErrorKind::FrameTooLarge { frame_type, length },
                                );
                                self.state = ParserState::Failed(err);
                                return Err(err);
                            }
                            if length == 0 {
                                self.state = ParserState::ReadingType;
                                let frame =
                                    self.decode_buffered_frame(frame_type, Piece::default())?;
                                return Ok(Some(frame));
                            }
                            self.state = ParserState::ReadingPayload {
                                frame_type,
                                remaining: length as usize,
                            };
                        }
                        None => {
                            if length > self.config.max_unknown_frame_bytes {
                                let err = H3FrameParseError::new(
                                    H3ErrorCode::ExcessiveLoad,
                                    H3FrameParseErrorKind::FrameTooLarge { frame_type, length },
                                );
                                self.state = ParserState::Failed(err);
                                return Err(err);
                            }
                            if length == 0 {
                                self.state = ParserState::ReadingType;
                                return Ok(Some(H3Frame::Unknown { frame_type, length }));
                            }
                            self.state = ParserState::SkippingUnknown {
                                frame_type,
                                total: length,
                                remaining: length,
                            };
                        }
                    }
                }
                ParserState::StreamingData { mut remaining } => {
                    if self.pending.is_empty() {
                        return Ok(None);
                    }
                    // Emit front segment zero-copy up to `remaining`.
                    let front_len = self.pending.iter().next().expect("pending non-empty").len();
                    let take_len = front_len.min(remaining.min(usize::MAX as u64) as usize);
                    let taken = self.pending.take_prefix(take_len);
                    let piece = taken.iter().next().expect("non-empty take_prefix").clone();
                    self.bytes_consumed += take_len as u64;
                    remaining -= take_len as u64;
                    if remaining == 0 {
                        self.state = ParserState::ReadingType;
                    } else {
                        self.state = ParserState::StreamingData { remaining };
                    }
                    return Ok(Some(H3Frame::Data {
                        data: piece,
                        frame_remaining: remaining,
                    }));
                }
                ParserState::SkippingUnknown {
                    frame_type,
                    total,
                    mut remaining,
                } => {
                    let avail = self.pending.len_bytes() as u64;
                    if avail == 0 {
                        return Ok(None);
                    }
                    let skip = avail.min(remaining) as usize;
                    self.pending.advance(skip);
                    self.bytes_consumed += skip as u64;
                    remaining -= skip as u64;
                    if remaining == 0 {
                        self.state = ParserState::ReadingType;
                        return Ok(Some(H3Frame::Unknown {
                            frame_type,
                            length: total,
                        }));
                    }
                    self.state = ParserState::SkippingUnknown {
                        frame_type,
                        total,
                        remaining,
                    };
                    return Ok(None);
                }
                ParserState::ReadingPayload {
                    frame_type,
                    mut remaining,
                } => {
                    if self.pending.is_empty() {
                        return Ok(None);
                    }
                    // Zero-copy fast path when entire frame payload sits inside the front `Piece`.
                    if self.payload_buf.is_empty()
                        && let Some(front) = self.pending.iter().next()
                        && front.len() >= remaining
                    {
                        let taken = self.pending.take_prefix(remaining);
                        self.bytes_consumed += remaining as u64;
                        let payload = taken.iter().next().expect("non-empty prefix").clone();
                        self.state = ParserState::ReadingType;
                        let frame = self.decode_buffered_frame(frame_type, payload)?;
                        return Ok(Some(frame));
                    }

                    let to_take = self.pending.len_bytes().min(remaining);
                    if self.payload_buf.is_empty() {
                        let _ = self.payload_buf.try_reclaim(remaining);
                        if self.payload_buf.capacity() < remaining {
                            self.payload_buf.reserve(remaining - self.payload_buf.len());
                        }
                    }
                    let prefix = self.pending.take_prefix(to_take);
                    for seg in prefix.iter() {
                        self.payload_buf.put_slice(seg.as_slice());
                    }
                    self.bytes_consumed += to_take as u64;
                    remaining -= to_take;
                    if remaining > 0 {
                        self.state = ParserState::ReadingPayload {
                            frame_type,
                            remaining,
                        };
                        return Ok(None);
                    }
                    let payload = Piece::from_bytes(self.payload_buf.split().freeze());
                    self.state = ParserState::ReadingType;
                    let frame = self.decode_buffered_frame(frame_type, payload)?;
                    return Ok(Some(frame));
                }
            }
        }
    }

    fn read_varint_from_pending(&mut self) -> Option<u64> {
        while !self.pending.is_empty() {
            let byte = self.pending.iter().next().expect("non-empty").as_slice()[0];
            self.pending.advance(1);
            self.bytes_consumed += 1;
            if let Some(val) = self.varint.feed_byte(byte) {
                return Some(val);
            }
        }
        None
    }

    fn decode_buffered_frame(
        &mut self,
        frame_type: u64,
        payload: Piece,
    ) -> Result<H3Frame, H3FrameParseError> {
        let res = parse_buffered_payload(frame_type, payload);
        if let Err(err) = res {
            self.state = ParserState::Failed(err);
        }
        res
    }
}

fn parse_buffered_payload(frame_type: u64, payload: Piece) -> Result<H3Frame, H3FrameParseError> {
    let bytes = payload.as_slice();
    match H3FrameType::from_u64(frame_type) {
        Some(H3FrameType::Headers) => Ok(H3Frame::Headers(payload)),
        Some(H3FrameType::CancelPush) => {
            let (id, used) = decode_varint(bytes).ok_or(H3FrameParseError::new(
                H3ErrorCode::FrameError,
                H3FrameParseErrorKind::MalformedPayload,
            ))?;
            if used != bytes.len() {
                return Err(H3FrameParseError::new(
                    H3ErrorCode::FrameError,
                    H3FrameParseErrorKind::MalformedPayload,
                ));
            }
            Ok(H3Frame::CancelPush(id))
        }
        Some(H3FrameType::GoAway) => {
            let (id, used) = decode_varint(bytes).ok_or(H3FrameParseError::new(
                H3ErrorCode::FrameError,
                H3FrameParseErrorKind::MalformedPayload,
            ))?;
            if used != bytes.len() {
                return Err(H3FrameParseError::new(
                    H3ErrorCode::FrameError,
                    H3FrameParseErrorKind::MalformedPayload,
                ));
            }
            Ok(H3Frame::GoAway(id))
        }
        Some(H3FrameType::MaxPushId) => {
            let (id, used) = decode_varint(bytes).ok_or(H3FrameParseError::new(
                H3ErrorCode::FrameError,
                H3FrameParseErrorKind::MalformedPayload,
            ))?;
            if used != bytes.len() {
                return Err(H3FrameParseError::new(
                    H3ErrorCode::FrameError,
                    H3FrameParseErrorKind::MalformedPayload,
                ));
            }
            Ok(H3Frame::MaxPushId(id))
        }
        Some(H3FrameType::PushPromise) => {
            let (push_id, used) = decode_varint(bytes).ok_or(H3FrameParseError::new(
                H3ErrorCode::FrameError,
                H3FrameParseErrorKind::MalformedPayload,
            ))?;
            Ok(H3Frame::PushPromise {
                push_id,
                header_block: payload.slice(used..),
            })
        }
        Some(H3FrameType::Settings) => {
            let settings = decode_settings_payload(bytes)?;
            Ok(H3Frame::Settings(settings))
        }
        _ => unreachable!("only buffered standard frame types reach parse_buffered_payload"),
    }
}

fn decode_settings_payload(bytes: &[u8]) -> Result<H3Settings, H3FrameParseError> {
    let mut pos = 0usize;
    let mut settings = H3Settings::default();
    let mut seen_ids: Vec<u64> = Vec::with_capacity(8);

    while pos < bytes.len() {
        let (id, id_len) = decode_varint(&bytes[pos..]).ok_or(H3FrameParseError::new(
            H3ErrorCode::FrameError,
            H3FrameParseErrorKind::MalformedPayload,
        ))?;
        pos += id_len;
        let (value, val_len) = decode_varint(&bytes[pos..]).ok_or(H3FrameParseError::new(
            H3ErrorCode::FrameError,
            H3FrameParseErrorKind::MalformedPayload,
        ))?;
        pos += val_len;

        if is_forbidden_h2_setting_id(id) {
            return Err(H3FrameParseError::new(
                H3ErrorCode::SettingsError,
                H3FrameParseErrorKind::ForbiddenH2SettingId(id),
            ));
        }
        if seen_ids.contains(&id) {
            return Err(H3FrameParseError::new(
                H3ErrorCode::SettingsError,
                H3FrameParseErrorKind::DuplicateSettingId(id),
            ));
        }
        seen_ids.push(id);

        match H3SettingId::from_u64(id) {
            Some(H3SettingId::QpackMaxTableCapacity) => {
                settings.qpack_max_table_capacity = value;
            }
            Some(H3SettingId::MaxFieldSectionSize) => {
                settings.max_field_section_size = Some(value);
            }
            Some(H3SettingId::QpackBlockedStreams) => {
                settings.qpack_blocked_streams = value;
            }
            None => {
                // Unknown and GREASE setting IDs are ignored per RFC 9114 section 7.2.4.
            }
        }
    }
    Ok(settings)
}

/// Refusal returned by [`H3FrameEncoder`] when a varint or length exceeds `2^62 - 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H3FrameEncodeError {
    VarIntOutOfRange(u64),
}

impl fmt::Display for H3FrameEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::VarIntOutOfRange(v) => write!(f, "RFC 9000 varint {v} exceeds {MAX_VARINT}"),
        }
    }
}

impl Error for H3FrameEncodeError {}

/// Zero-copy vectored HTTP/3 frame encoder writing varint headers into reusable [`BytesMut`]
/// scratch and appending payload [`Piece`]s / [`PieceChain`]s without copying payload bytes.
#[derive(Debug)]
pub struct H3FrameEncoder {
    scratch: BytesMut,
    scratch_chunk_size: usize,
}

impl Default for H3FrameEncoder {
    fn default() -> Self {
        Self::new()
    }
}

impl H3FrameEncoder {
    /// Default scratch slab size in bytes (512 B).
    pub const DEFAULT_SCRATCH_CAPACITY: usize = 512;

    /// Creates a new encoder with default scratch capacity.
    pub fn new() -> Self {
        Self::with_scratch_capacity(Self::DEFAULT_SCRATCH_CAPACITY)
    }

    /// Creates a new encoder with caller-configured scratch capacity.
    pub fn with_scratch_capacity(capacity: usize) -> Self {
        let cap = capacity.max(64);
        Self {
            scratch: BytesMut::with_capacity(cap),
            scratch_chunk_size: cap,
        }
    }

    /// Encodes a unidirectional stream type varint onto `out`.
    pub fn encode_uni_stream_type(
        &mut self,
        stream_type: u64,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        self.ensure_scratch(8);
        let n = encode_varint_mut(stream_type, &mut self.scratch)?;
        out.push(BufferPool::carve_piece(&mut self.scratch, n));
        Ok(())
    }

    /// Encodes a `DATA` (`0x00`) frame around `payload` without copying payload bytes.
    pub fn encode_data(
        &mut self,
        payload: PieceChain,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        let len = payload.len_bytes() as u64;
        self.push_type_and_len(H3FrameType::Data as u64, len, out)?;
        out.push_chain(payload);
        Ok(())
    }

    /// Encodes a `HEADERS` (`0x01`) frame around `header_block` without copying payload bytes.
    pub fn encode_headers(
        &mut self,
        header_block: Piece,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        let len = header_block.len() as u64;
        self.push_type_and_len(H3FrameType::Headers as u64, len, out)?;
        out.push(header_block);
        Ok(())
    }

    /// Encodes a `SETTINGS` (`0x04`) frame.
    pub fn encode_settings(
        &mut self,
        settings: &H3Settings,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        let mut payload = Vec::with_capacity(32);
        if settings.qpack_max_table_capacity > 0 {
            encode_varint(H3SettingId::QpackMaxTableCapacity as u64, &mut payload)?;
            encode_varint(settings.qpack_max_table_capacity, &mut payload)?;
        }
        if let Some(max_field) = settings.max_field_section_size {
            encode_varint(H3SettingId::MaxFieldSectionSize as u64, &mut payload)?;
            encode_varint(max_field, &mut payload)?;
        }
        if settings.qpack_blocked_streams > 0 {
            encode_varint(H3SettingId::QpackBlockedStreams as u64, &mut payload)?;
            encode_varint(settings.qpack_blocked_streams, &mut payload)?;
        }
        let header_and_body = 16 + payload.len();
        self.ensure_scratch(header_and_body);
        let n1 = encode_varint_mut(H3FrameType::Settings as u64, &mut self.scratch)?;
        let n2 = encode_varint_mut(payload.len() as u64, &mut self.scratch)?;
        self.scratch.put_slice(&payload);
        out.push(BufferPool::carve_piece(
            &mut self.scratch,
            n1 + n2 + payload.len(),
        ));
        Ok(())
    }

    /// Encodes a `GOAWAY` (`0x07`) frame carrying `id`.
    pub fn encode_goaway(
        &mut self,
        id: u64,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        self.encode_single_varint_frame(H3FrameType::GoAway as u64, id, out)
    }

    /// Encodes a `CANCEL_PUSH` (`0x03`) frame carrying `push_id`.
    pub fn encode_cancel_push(
        &mut self,
        push_id: u64,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        self.encode_single_varint_frame(H3FrameType::CancelPush as u64, push_id, out)
    }

    /// Encodes a `MAX_PUSH_ID` (`0x0d`) frame carrying `push_id`.
    pub fn encode_max_push_id(
        &mut self,
        push_id: u64,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        self.encode_single_varint_frame(H3FrameType::MaxPushId as u64, push_id, out)
    }

    /// Encodes a `PUSH_PROMISE` (`0x05`) frame (useful for conformance tests).
    pub fn encode_push_promise(
        &mut self,
        push_id: u64,
        header_block: Piece,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        let id_len = varint_len(push_id).ok_or(H3FrameEncodeError::VarIntOutOfRange(push_id))?;
        let total_len = (id_len as u64).saturating_add(header_block.len() as u64);
        self.ensure_scratch(24);
        let n1 = encode_varint_mut(H3FrameType::PushPromise as u64, &mut self.scratch)?;
        let n2 = encode_varint_mut(total_len, &mut self.scratch)?;
        let n3 = encode_varint_mut(push_id, &mut self.scratch)?;
        out.push(BufferPool::carve_piece(&mut self.scratch, n1 + n2 + n3));
        out.push(header_block);
        Ok(())
    }

    fn encode_single_varint_frame(
        &mut self,
        frame_type: u64,
        value: u64,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        let val_len = varint_len(value).ok_or(H3FrameEncodeError::VarIntOutOfRange(value))?;
        self.ensure_scratch(24);
        let n1 = encode_varint_mut(frame_type, &mut self.scratch)?;
        let n2 = encode_varint_mut(val_len as u64, &mut self.scratch)?;
        let n3 = encode_varint_mut(value, &mut self.scratch)?;
        out.push(BufferPool::carve_piece(&mut self.scratch, n1 + n2 + n3));
        Ok(())
    }

    fn push_type_and_len(
        &mut self,
        frame_type: u64,
        length: u64,
        out: &mut PieceChain,
    ) -> Result<(), H3FrameEncodeError> {
        self.ensure_scratch(16);
        let n1 = encode_varint_mut(frame_type, &mut self.scratch)?;
        let n2 = encode_varint_mut(length, &mut self.scratch)?;
        out.push(BufferPool::carve_piece(&mut self.scratch, n1 + n2));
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
}

#[cfg(test)]
mod tests {
    use crate::piece::{Piece, PieceChain};

    use super::{
        H3ErrorCode, H3Frame, H3FrameEncodeError, H3FrameEncoder, H3FrameParseError,
        H3FrameParseErrorKind, H3FrameParser, H3FrameParserConfig, H3FrameType, H3SettingId,
        H3Settings, H3UniStreamType, MAX_VARINT, decode_varint, encode_varint, is_grease_id,
        varint_len,
    };

    fn collect_chain(chain: &PieceChain) -> Vec<u8> {
        let mut out = Vec::with_capacity(chain.len_bytes());
        for seg in chain.iter() {
            out.extend_from_slice(seg.as_slice());
        }
        out
    }

    #[derive(Debug, PartialEq, Eq)]
    enum NormalizedEvent {
        Data(Vec<u8>),
        Headers(Vec<u8>),
        Settings(H3Settings),
        GoAway(u64),
        CancelPush(u64),
        MaxPushId(u64),
        PushPromise(u64, Vec<u8>),
        Unknown(u64, u64),
    }

    fn parse_normalized(
        wire: &[u8],
        cfg: H3FrameParserConfig,
        chunk_size: usize,
    ) -> (Vec<NormalizedEvent>, Option<(H3FrameParseError, u64)>) {
        let mut parser = H3FrameParser::new(cfg).unwrap();
        let mut events = Vec::new();
        let mut data_acc: Option<Vec<u8>> = None;
        let step = if chunk_size == 0 {
            wire.len().max(1)
        } else {
            chunk_size
        };
        for chunk in wire.chunks(step) {
            parser.push(Piece::from(chunk.to_vec()));
            loop {
                match parser.next_frame() {
                    Ok(Some(H3Frame::Data {
                        data,
                        frame_remaining,
                    })) => {
                        data_acc
                            .get_or_insert_with(Vec::new)
                            .extend_from_slice(data.as_slice());
                        if frame_remaining == 0 {
                            events.push(NormalizedEvent::Data(data_acc.take().unwrap()));
                        }
                    }
                    Ok(Some(H3Frame::Headers(p))) => {
                        events.push(NormalizedEvent::Headers(p.as_slice().to_vec()));
                    }
                    Ok(Some(H3Frame::Settings(s))) => events.push(NormalizedEvent::Settings(s)),
                    Ok(Some(H3Frame::GoAway(id))) => events.push(NormalizedEvent::GoAway(id)),
                    Ok(Some(H3Frame::CancelPush(id))) => {
                        events.push(NormalizedEvent::CancelPush(id))
                    }
                    Ok(Some(H3Frame::MaxPushId(id))) => events.push(NormalizedEvent::MaxPushId(id)),
                    Ok(Some(H3Frame::PushPromise {
                        push_id,
                        header_block,
                    })) => events.push(NormalizedEvent::PushPromise(
                        push_id,
                        header_block.as_slice().to_vec(),
                    )),
                    Ok(Some(H3Frame::Unknown { frame_type, length })) => {
                        events.push(NormalizedEvent::Unknown(frame_type, length))
                    }
                    Ok(None) => break,
                    Err(e) => return (events, Some((e, parser.bytes_consumed()))),
                }
            }
        }
        if let Err(e) = parser.finish_eof() {
            return (events, Some((e, parser.bytes_consumed())));
        }
        (events, None)
    }

    #[test]
    fn rfc_9000_varint_vectors_and_boundaries_round_trip() {
        // RFC 9000 Appendix A.1 exact vectors.
        assert_eq!(decode_varint(&[0x25]), Some((37, 1)));
        assert_eq!(decode_varint(&[0x40, 0x25]), Some((37, 2))); // non-minimal 2-byte form
        assert_eq!(decode_varint(&[0x7b, 0xbd]), Some((15_293, 2)));
        assert_eq!(
            decode_varint(&[0x9d, 0x7f, 0x3e, 0x7d]),
            Some((494_878_333, 4))
        );
        assert_eq!(
            decode_varint(&[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c]),
            Some((151_288_809_941_952_652, 8))
        );

        for (val, expected_len) in [
            (0u64, 1),
            (63, 1),
            (64, 2),
            (16_383, 2),
            (16_384, 4),
            (1_073_741_823, 4),
            (1_073_741_824, 8),
            (MAX_VARINT, 8),
        ] {
            assert_eq!(varint_len(val), Some(expected_len));
            let mut buf = Vec::new();
            assert_eq!(encode_varint(val, &mut buf), Ok(expected_len));
            assert_eq!(decode_varint(&buf), Some((val, expected_len)));
        }

        let mut buf = Vec::new();
        assert_eq!(
            encode_varint(MAX_VARINT + 1, &mut buf),
            Err(H3FrameEncodeError::VarIntOutOfRange(MAX_VARINT + 1))
        );
    }

    #[test]
    fn h3_enum_discriminants_round_trip() {
        for ft in [
            H3FrameType::Data,
            H3FrameType::Headers,
            H3FrameType::CancelPush,
            H3FrameType::Settings,
            H3FrameType::PushPromise,
            H3FrameType::GoAway,
            H3FrameType::MaxPushId,
        ] {
            assert_eq!(H3FrameType::from_u64(ft as u64), Some(ft));
        }
        assert_eq!(H3FrameType::from_u64(0x02), None);

        for st in [
            H3UniStreamType::Control,
            H3UniStreamType::Push,
            H3UniStreamType::QpackEncoder,
            H3UniStreamType::QpackDecoder,
        ] {
            assert_eq!(H3UniStreamType::from_u64(st as u64), Some(st));
        }
        assert_eq!(H3UniStreamType::from_u64(0x21), None);

        for sid in [
            H3SettingId::QpackMaxTableCapacity,
            H3SettingId::MaxFieldSectionSize,
            H3SettingId::QpackBlockedStreams,
        ] {
            assert_eq!(H3SettingId::from_u64(sid as u64), Some(sid));
        }

        for ec in [
            H3ErrorCode::NoError,
            H3ErrorCode::GeneralProtocolError,
            H3ErrorCode::InternalError,
            H3ErrorCode::StreamCreationError,
            H3ErrorCode::ClosedCriticalStream,
            H3ErrorCode::FrameUnexpected,
            H3ErrorCode::FrameError,
            H3ErrorCode::ExcessiveLoad,
            H3ErrorCode::IdError,
            H3ErrorCode::SettingsError,
            H3ErrorCode::MissingSettings,
            H3ErrorCode::RequestRejected,
            H3ErrorCode::RequestCanceled,
            H3ErrorCode::RequestIncomplete,
            H3ErrorCode::MessageError,
            H3ErrorCode::ConnectError,
            H3ErrorCode::VersionFallback,
            H3ErrorCode::QpackDecompressionFailed,
            H3ErrorCode::QpackEncoderStreamError,
            H3ErrorCode::QpackDecoderStreamError,
        ] {
            assert_eq!(H3ErrorCode::from_u64(ec as u64), Some(ec));
            assert_eq!(ec.to_varint().into_inner(), ec as u64);
        }
        assert!(is_grease_id(0x21));
        assert!(is_grease_id(0x40));
        assert!(!is_grease_id(0x22));
    }

    #[test]
    fn frame_codec_and_grease_skip_are_split_invariant() {
        let mut enc = H3FrameEncoder::new();
        let mut chain = PieceChain::empty();
        let settings = H3Settings {
            qpack_max_table_capacity: 4096,
            max_field_section_size: Some(32_768),
            qpack_blocked_streams: 16,
        };
        enc.encode_settings(&settings, &mut chain).unwrap();
        enc.encode_headers(Piece::from_static(b"\x00\x00\xd1"), &mut chain)
            .unwrap();
        let mut body = PieceChain::empty();
        body.push(Piece::from_static(b"hello "));
        body.push(Piece::from_static(b"http3"));
        enc.encode_data(body, &mut chain).unwrap();
        enc.encode_goaway(12, &mut chain).unwrap();
        enc.encode_cancel_push(4, &mut chain).unwrap();
        enc.encode_max_push_id(8, &mut chain).unwrap();
        enc.encode_push_promise(2, Piece::from_static(b"pp"), &mut chain)
            .unwrap();

        let mut wire = collect_chain(&chain);
        // Append a GREASE frame (0x1f * 3 + 0x21 = 0x7e) with 9 bytes payload.
        encode_varint(0x1f * 3 + 0x21, &mut wire).unwrap();
        encode_varint(9, &mut wire).unwrap();
        wire.extend_from_slice(b"grease123");

        let cfg = H3FrameParserConfig::default();
        let (expected, err) = parse_normalized(&wire, cfg, 0);
        assert_eq!(err, None);
        assert_eq!(expected.len(), 8);
        assert_eq!(expected[0], NormalizedEvent::Settings(settings));
        assert_eq!(expected[2], NormalizedEvent::Data(b"hello http3".to_vec()));
        assert_eq!(expected[7], NormalizedEvent::Unknown(0x7e, 9));

        for chunk in [1, 7, 31, 127] {
            let (actual, chunk_err) = parse_normalized(&wire, cfg, chunk);
            assert_eq!(chunk_err, None, "chunk={chunk}");
            assert_eq!(actual, expected, "chunk={chunk}");
        }
    }

    #[test]
    fn reserved_h2_frame_types_and_forbidden_or_duplicate_settings_rejected_split_invariant() {
        let cfg = H3FrameParserConfig::default();
        // Reserved HTTP/2 frame types (0x02, 0x06, 0x08, 0x09) -> H3_FRAME_UNEXPECTED at byte 1.
        for bad_ty in [0x02u64, 0x06, 0x08, 0x09] {
            let mut wire = Vec::new();
            encode_varint(bad_ty, &mut wire).unwrap();
            encode_varint(0, &mut wire).unwrap();
            for chunk in [0, 1] {
                let (_, err) = parse_normalized(&wire, cfg, chunk);
                let (e, offset) = err.expect("reserved H2 frame type must fail");
                assert_eq!(e.code, H3ErrorCode::FrameUnexpected);
                assert_eq!(e.kind, H3FrameParseErrorKind::ReservedH2FrameType(bad_ty));
                assert_eq!(offset, 1);
            }
        }

        // Forbidden H2 setting IDs (0x00, 0x02, 0x03, 0x04, 0x05) -> H3_SETTINGS_ERROR.
        for bad_id in [0x00u64, 0x02, 0x03, 0x04, 0x05] {
            let mut payload = Vec::new();
            encode_varint(bad_id, &mut payload).unwrap();
            encode_varint(1, &mut payload).unwrap();
            let mut wire = Vec::new();
            encode_varint(H3FrameType::Settings as u64, &mut wire).unwrap();
            encode_varint(payload.len() as u64, &mut wire).unwrap();
            wire.extend_from_slice(&payload);
            for chunk in [0, 1, 7] {
                let (_, err) = parse_normalized(&wire, cfg, chunk);
                let (e, _) = err.expect("forbidden H2 setting must fail");
                assert_eq!(e.code, H3ErrorCode::SettingsError);
                assert_eq!(e.kind, H3FrameParseErrorKind::ForbiddenH2SettingId(bad_id));
            }
        }

        // Duplicate setting ID (even a GREASE setting ID!) -> H3_SETTINGS_ERROR.
        let mut dup_payload = Vec::new();
        encode_varint(0x21, &mut dup_payload).unwrap();
        encode_varint(1, &mut dup_payload).unwrap();
        encode_varint(0x21, &mut dup_payload).unwrap();
        encode_varint(2, &mut dup_payload).unwrap();
        let mut wire = Vec::new();
        encode_varint(H3FrameType::Settings as u64, &mut wire).unwrap();
        encode_varint(dup_payload.len() as u64, &mut wire).unwrap();
        wire.extend_from_slice(&dup_payload);
        let (_, err) = parse_normalized(&wire, cfg, 1);
        assert_eq!(err.unwrap().0.code, H3ErrorCode::SettingsError);

        // Single unknown/GREASE setting ID is ignored cleanly.
        let mut grease_payload = Vec::new();
        encode_varint(0x21, &mut grease_payload).unwrap();
        encode_varint(99, &mut grease_payload).unwrap();
        encode_varint(H3SettingId::MaxFieldSectionSize as u64, &mut grease_payload).unwrap();
        encode_varint(8192, &mut grease_payload).unwrap();
        let mut ok_wire = Vec::new();
        encode_varint(H3FrameType::Settings as u64, &mut ok_wire).unwrap();
        encode_varint(grease_payload.len() as u64, &mut ok_wire).unwrap();
        ok_wire.extend_from_slice(&grease_payload);
        let (ev, err) = parse_normalized(&ok_wire, cfg, 1);
        assert_eq!(err, None);
        assert_eq!(
            ev,
            vec![NormalizedEvent::Settings(H3Settings {
                qpack_max_table_capacity: 0,
                max_field_section_size: Some(8192),
                qpack_blocked_streams: 0,
            })]
        );
    }
}
