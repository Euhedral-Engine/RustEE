//! Protocol error categories, refusal wrappers, and panic-contained server error reply formatting.

use std::error::Error;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::message::{HeaderList, HeaderName, KnownHeader, ParseError, RequestHead, Version};
use crate::piece::PieceChain;

/// Transport-level HTTP/1.1, HTTP/2 (RFC 9113), and HTTP/3 (RFC 9114) protocol error categories.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProtocolError {
    /// Graceful shutdown (`H2 NO_ERROR`, `H3_NO_ERROR`).
    NoError = 0,
    /// Unspecified protocol violation (`H2 PROTOCOL_ERROR`, `H3_GENERAL_PROTOCOL_ERROR`).
    ProtocolViolation = 1,
    /// Implementation internal error (`H2 INTERNAL_ERROR`, `H3_INTERNAL_ERROR`).
    InternalError = 2,
    /// Flow-control limits exceeded (`H2 FLOW_CONTROL_ERROR`).
    FlowControlError = 3,
    /// `SETTINGS` acknowledgement timeout (`H2 SETTINGS_TIMEOUT`).
    SettingsTimeout = 4,
    /// Frame received for closed stream (`H2 STREAM_CLOSED`).
    StreamClosed = 5,
    /// Frame size invalid (`H2 FRAME_SIZE_ERROR`, `H3_FRAME_ERROR`).
    FrameSizeError = 6,
    /// Stream refused prior to processing (`H2 REFUSED_STREAM`, `H3_REQUEST_REJECTED`).
    RefusedStream = 7,
    /// Stream canceled (`H2 CANCEL`, `H3_REQUEST_CANCELLED`).
    Canceled = 8,
    /// HPACK/QPACK compression failure (`H2 COMPRESSION_ERROR`, `QPACK_DECOMPRESSION_FAILED`).
    CompressionError = 9,
    /// CONNECT error (`H2 CONNECT_ERROR`, `H3_CONNECT_ERROR`).
    ConnectError = 10,
    /// Peer exhibiting excessive load or flood (`H2 ENHANCE_YOUR_CALM`, `H3_EXCESSIVE_LOAD`).
    EnhanceYourCalm = 11,
    /// Transport security requirements not met (`H2 INADEQUATE_SECURITY`).
    InadequateSecurity = 12,
    /// HTTP/1.1 required (`H2 HTTP_1_1_REQUIRED`, `H3_VERSION_FALLBACK`).
    Http11Required = 13,
    /// Malformed HTTP message semantics (`H3_MESSAGE_ERROR`).
    MessageError = 14,
    /// Peer closed a critical HTTP/3 unidirectional stream (`H3_CLOSED_CRITICAL_STREAM`).
    ClosedCriticalStream = 15,
    /// Initial `SETTINGS` frame missing on HTTP/3 control stream (`H3_MISSING_SETTINGS`).
    MissingSettings = 16,
    /// Invalid or forbidden `SETTINGS` identifier (`H3_SETTINGS_ERROR`).
    SettingsError = 17,
    /// Forbidden or duplicate stream creation (`H3_STREAM_CREATION_ERROR`).
    StreamCreationError = 18,
    /// Frame not permitted in current stream state (`H3_FRAME_UNEXPECTED`).
    FrameUnexpected = 19,
    /// Request stream ended before full message was received (`H3_REQUEST_INCOMPLETE`).
    RequestIncomplete = 20,
    /// Invalid or exceeded stream/push identifier (`H3_ID_ERROR`).
    IdError = 21,
}

impl ProtocolError {
    /// Total number of [`ProtocolError`] variants.
    pub const COUNT: usize = 22;

    /// Decodes a [`ProtocolError`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::NoError),
            1 => Some(Self::ProtocolViolation),
            2 => Some(Self::InternalError),
            3 => Some(Self::FlowControlError),
            4 => Some(Self::SettingsTimeout),
            5 => Some(Self::StreamClosed),
            6 => Some(Self::FrameSizeError),
            7 => Some(Self::RefusedStream),
            8 => Some(Self::Canceled),
            9 => Some(Self::CompressionError),
            10 => Some(Self::ConnectError),
            11 => Some(Self::EnhanceYourCalm),
            12 => Some(Self::InadequateSecurity),
            13 => Some(Self::Http11Required),
            14 => Some(Self::MessageError),
            15 => Some(Self::ClosedCriticalStream),
            16 => Some(Self::MissingSettings),
            17 => Some(Self::SettingsError),
            18 => Some(Self::StreamCreationError),
            19 => Some(Self::FrameUnexpected),
            20 => Some(Self::RequestIncomplete),
            21 => Some(Self::IdError),
            _ => None,
        }
    }

    /// Maps this error to its RFC 9113 section 7 HTTP/2 32-bit wire error code.
    #[inline]
    pub const fn h2_code(self) -> u32 {
        match self {
            Self::NoError => 0x0,
            Self::ProtocolViolation
            | Self::MessageError
            | Self::ClosedCriticalStream
            | Self::MissingSettings
            | Self::SettingsError
            | Self::StreamCreationError
            | Self::FrameUnexpected
            | Self::RequestIncomplete
            | Self::IdError => 0x1,
            Self::InternalError => 0x2,
            Self::FlowControlError => 0x3,
            Self::SettingsTimeout => 0x4,
            Self::StreamClosed => 0x5,
            Self::FrameSizeError => 0x6,
            Self::RefusedStream => 0x7,
            Self::Canceled => 0x8,
            Self::CompressionError => 0x9,
            Self::ConnectError => 0xa,
            Self::EnhanceYourCalm => 0xb,
            Self::InadequateSecurity => 0xc,
            Self::Http11Required => 0xd,
        }
    }

    /// Decodes a standard RFC 9113 HTTP/2 error code (`0x0..=0xd`).
    #[inline]
    pub const fn from_h2_code(code: u32) -> Option<Self> {
        match code {
            0x0 => Some(Self::NoError),
            0x1 => Some(Self::ProtocolViolation),
            0x2 => Some(Self::InternalError),
            0x3 => Some(Self::FlowControlError),
            0x4 => Some(Self::SettingsTimeout),
            0x5 => Some(Self::StreamClosed),
            0x6 => Some(Self::FrameSizeError),
            0x7 => Some(Self::RefusedStream),
            0x8 => Some(Self::Canceled),
            0x9 => Some(Self::CompressionError),
            0xa => Some(Self::ConnectError),
            0xb => Some(Self::EnhanceYourCalm),
            0xc => Some(Self::InadequateSecurity),
            0xd => Some(Self::Http11Required),
            _ => None,
        }
    }

    /// Maps this error to its RFC 9114 section 8.1 / RFC 9204 HTTP/3 64-bit wire error code.
    #[inline]
    pub const fn h3_code(self) -> u64 {
        match self {
            Self::NoError => 0x0100,
            Self::ProtocolViolation
            | Self::FlowControlError
            | Self::SettingsTimeout
            | Self::StreamClosed
            | Self::InadequateSecurity => 0x0101,
            Self::InternalError => 0x0102,
            Self::StreamCreationError => 0x0103,
            Self::ClosedCriticalStream => 0x0104,
            Self::FrameUnexpected => 0x0105,
            Self::FrameSizeError => 0x0106,
            Self::EnhanceYourCalm => 0x0107,
            Self::IdError => 0x0108,
            Self::SettingsError => 0x0109,
            Self::MissingSettings => 0x010a,
            Self::RefusedStream => 0x010b,
            Self::Canceled => 0x010c,
            Self::RequestIncomplete => 0x010d,
            Self::MessageError => 0x010e,
            Self::ConnectError => 0x010f,
            Self::Http11Required => 0x0110,
            Self::CompressionError => 0x0200,
        }
    }

    /// Decodes a standard RFC 9114 / RFC 9204 HTTP/3 wire error code.
    #[inline]
    pub const fn from_h3_code(code: u64) -> Option<Self> {
        match code {
            0x0100 => Some(Self::NoError),
            0x0101 => Some(Self::ProtocolViolation),
            0x0102 => Some(Self::InternalError),
            0x0103 => Some(Self::StreamCreationError),
            0x0104 => Some(Self::ClosedCriticalStream),
            0x0105 => Some(Self::FrameUnexpected),
            0x0106 => Some(Self::FrameSizeError),
            0x0107 => Some(Self::EnhanceYourCalm),
            0x0108 => Some(Self::IdError),
            0x0109 => Some(Self::SettingsError),
            0x010a => Some(Self::MissingSettings),
            0x010b => Some(Self::RefusedStream),
            0x010c => Some(Self::Canceled),
            0x010d => Some(Self::RequestIncomplete),
            0x010e => Some(Self::MessageError),
            0x010f => Some(Self::ConnectError),
            0x0110 => Some(Self::Http11Required),
            0x0200 => Some(Self::CompressionError),
            _ => None,
        }
    }
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for ProtocolError {}

/// Why an already-opened inbound server stream was aborted before completing cleanly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamAbortReason {
    /// Peer reset or canceled the stream.
    PeerReset(ProtocolError),
    /// Peer closed the transport before framing completed.
    PeerClosed,
    /// Protocol or framing violation detected on the stream or connection.
    Protocol(ProtocolError),
    /// Local cancellation or forced shutdown ended the stream.
    LocalCancel,
    /// A configured read or drain deadline expired.
    TimedOut,
}

impl fmt::Display for StreamAbortReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PeerReset(err) => write!(f, "peer reset stream ({err})"),
            Self::PeerClosed => f.write_str("peer closed connection before stream ended"),
            Self::Protocol(err) => write!(f, "protocol error ({err})"),
            Self::LocalCancel => f.write_str("stream canceled locally"),
            Self::TimedOut => f.write_str("stream timed out"),
        }
    }
}

impl Error for StreamAbortReason {}

/// Explicit abort cause passed by a client caller to `ClientStreamHandle::error`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamClientError {
    /// Caller canceled the request stream.
    Canceled,
    /// Caller aborted due to an application-level internal error.
    Internal,
    /// Caller aborted with an explicit [`ProtocolError`].
    Protocol(ProtocolError),
}

impl StreamClientError {
    /// Converts this client stream error into its transport [`ProtocolError`].
    #[inline]
    pub const fn to_protocol_error(self) -> ProtocolError {
        match self {
            Self::Canceled => ProtocolError::Canceled,
            Self::Internal => ProtocolError::InternalError,
            Self::Protocol(err) => err,
        }
    }
}

impl fmt::Display for StreamClientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Canceled => f.write_str("client stream canceled"),
            Self::Internal => f.write_str("client stream internal error"),
            Self::Protocol(err) => write!(f, "client stream protocol error ({err})"),
        }
    }
}

impl Error for StreamClientError {}

/// Why a non-blocking stream or call boundary refused input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefuseReason {
    /// The bounded outbound command queue is full.
    QueueFull,
    /// The stream or connection is already closed, completed, or reset.
    Closed,
    /// The stream or call has been canceled.
    Canceled,
    /// The operation is not valid for the stream's communication method or current state.
    InvalidState,
}

impl fmt::Display for RefuseReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::QueueFull => f.write_str("bounded outbound queue is full"),
            Self::Closed => f.write_str("stream is already closed"),
            Self::Canceled => f.write_str("stream is canceled"),
            Self::InvalidState => f.write_str("operation is invalid for current stream state"),
        }
    }
}

impl Error for RefuseReason {}

/// Error returned when a non-blocking operation refuses caller input, returning the caller's
/// `payload` untouched with zero side effects.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused<T> {
    pub reason: RefuseReason,
    pub payload: T,
}

impl<T> Refused<T> {
    /// Creates a refusal carrying `reason` and the untouched `payload`.
    #[inline]
    pub const fn new(reason: RefuseReason, payload: T) -> Self {
        Self { reason, payload }
    }

    /// Extracts the untouched caller payload.
    #[inline]
    pub fn into_payload(self) -> T {
        self.payload
    }
}

impl<T> fmt::Display for Refused<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "operation refused: {}", self.reason)
    }
}

impl<T: fmt::Debug> Error for Refused<T> {}

/// Why the server itself generated an error response instead of a handler response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServerErrorOrigin {
    /// Wire parsing refused the request (`400`, `411`, `413`, `414`, `431`, `505`).
    Parse(ParseError),
    /// Request header or body read deadline expired (`408`).
    ReadTimeout,
    /// TLS SNI / certificate authority mismatch on HTTP/2 or HTTP/3 (`421`).
    MisdirectedAuthority,
    /// Unsupported method or protocol (`501`, `505`).
    UnsupportedMethodOrProto,
    /// Overload or admission refusal (`503`).
    ServiceUnavailable,
    /// `Frame::execute` returned `FrameError::Failed` or panicked (`500`).
    HandlerFailed,
    /// Terminal `ServerResponder` finished without answering (`500`).
    ResponderDropped,
}

/// Factual context supplied to [`ErrorReplyFormatter::format_error`].
#[derive(Debug)]
pub struct ErrorReplyContext<'a> {
    pub status: u16,
    pub origin: ServerErrorOrigin,
    pub version: Version,
    /// Present whenever request headers were validly parsed before the error occurred.
    pub request_head: Option<&'a RequestHead>,
}

/// Error response produced by a caller-supplied [`ErrorReplyFormatter`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ErrorReply {
    /// Must lie in `400..=599`; out-of-range values trigger safe status-only fallback.
    pub status: u16,
    /// Additional response headers (framing and hop-by-hop headers are forbidden).
    pub headers: HeaderList,
    /// Optional error response body pieces.
    pub body: PieceChain,
}

impl ErrorReply {
    /// Constructs a status-only error reply with no extra headers and an empty body.
    #[inline]
    pub fn status_only(status: u16) -> Self {
        Self {
            status,
            headers: HeaderList::new(),
            body: PieceChain::empty(),
        }
    }
}

/// Caller-configurable hook for formatting server-generated `4xx`/`5xx` replies uniformly across
/// HTTP/1.1, HTTP/2, and HTTP/3.
pub trait ErrorReplyFormatter: Send + Sync + 'static {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply;
}

/// Default [`ErrorReplyFormatter`] emitting a minimal status-only reply with an empty body.
#[derive(Clone, Copy, Debug, Default)]
pub struct DefaultErrorReplyFormatter;

impl ErrorReplyFormatter for DefaultErrorReplyFormatter {
    #[inline]
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        ErrorReply::status_only(ctx.status)
    }
}

/// Why [`invoke_error_formatter`] rejected the caller formatter's output and fell back to a
/// minimal status-only reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorFormatFallback {
    /// The formatter panicked and was contained via `catch_unwind`.
    Panicked,
    /// The formatter returned a status code outside `400..=599`.
    InvalidStatus(u16),
    /// The formatter emitted a forbidden framing, hop-by-hop, or pseudo-header.
    ForbiddenHeader,
}

/// Validated output of [`invoke_error_formatter`].
#[derive(Debug, PartialEq, Eq)]
pub struct FormattedErrorReply {
    /// Guaranteed to have `status` in `400..=599` and zero forbidden framing/hop-by-hop headers.
    pub reply: ErrorReply,
    /// `Some(reason)` when the formatter panicked or returned an invalid reply and fallback ran.
    pub fallback: Option<ErrorFormatFallback>,
}

/// Returns `true` when `name` is forbidden in caller-formatted error replies across HTTP/1.1,
/// HTTP/2, and HTTP/3.
#[inline]
pub fn is_forbidden_error_reply_header(name: &HeaderName) -> bool {
    match name {
        HeaderName::Known(k) => matches!(
            k,
            KnownHeader::ContentLength
                | KnownHeader::TransferEncoding
                | KnownHeader::Connection
                | KnownHeader::KeepAlive
                | KnownHeader::ProxyConnection
                | KnownHeader::Upgrade
                | KnownHeader::Te
        ),
        HeaderName::Custom(custom) => custom.as_bytes().starts_with(b":"),
    }
}

/// Safely invokes `formatter.format_error(ctx)` inside `catch_unwind` and structurally validates
/// the returned [`ErrorReply`].
///
/// Guarantees that the returned reply always has a status in `400..=599` and never carries
/// forbidden framing, hop-by-hop, or pseudo-headers. Any panic or violation falls back cleanly to
/// a status-only reply using `ctx.status` (or `500` if `ctx.status` itself is outside `400..=599`)
/// and reports the fallback reason for server counters.
#[cold]
#[inline(never)]
pub fn invoke_error_formatter(
    formatter: &dyn ErrorReplyFormatter,
    ctx: &ErrorReplyContext<'_>,
) -> FormattedErrorReply {
    let fallback_status = if (400..=599).contains(&ctx.status) {
        ctx.status
    } else {
        500
    };

    let Ok(reply) = catch_unwind(AssertUnwindSafe(|| formatter.format_error(ctx))) else {
        return FormattedErrorReply {
            reply: ErrorReply::status_only(fallback_status),
            fallback: Some(ErrorFormatFallback::Panicked),
        };
    };

    if !(400..=599).contains(&reply.status) {
        return FormattedErrorReply {
            reply: ErrorReply::status_only(fallback_status),
            fallback: Some(ErrorFormatFallback::InvalidStatus(reply.status)),
        };
    }

    if reply
        .headers
        .iter()
        .any(|field| is_forbidden_error_reply_header(&field.name))
    {
        return FormattedErrorReply {
            reply: ErrorReply::status_only(fallback_status),
            fallback: Some(ErrorFormatFallback::ForbiddenHeader),
        };
    }

    FormattedErrorReply {
        reply,
        fallback: None,
    }
}

#[cfg(test)]
mod tests {
    use crate::message::{HeaderList, HeaderValue, KnownHeader, Version};
    use crate::piece::{Piece, PieceChain};

    use super::{
        DefaultErrorReplyFormatter, ErrorFormatFallback, ErrorReply, ErrorReplyContext,
        ErrorReplyFormatter, ProtocolError, RefuseReason, Refused, ServerErrorOrigin,
        StreamClientError, invoke_error_formatter,
    };

    #[test]
    fn protocol_error_discriminants_and_wire_codes_round_trip() {
        for raw in 0..ProtocolError::COUNT as u8 {
            let err = ProtocolError::from_u8(raw).expect("valid discriminant");
            assert_eq!(err as u8, raw);
            assert!(ProtocolError::from_h2_code(err.h2_code()).is_some());
            assert!(ProtocolError::from_h3_code(err.h3_code()).is_some());
        }
        assert_eq!(ProtocolError::from_u8(ProtocolError::COUNT as u8), None);
        assert_eq!(
            ProtocolError::from_h2_code(0x0),
            Some(ProtocolError::NoError)
        );
        assert_eq!(
            ProtocolError::from_h2_code(0x7),
            Some(ProtocolError::RefusedStream)
        );
        assert_eq!(ProtocolError::from_h2_code(0xff), None);
        assert_eq!(
            ProtocolError::from_h3_code(0x0104),
            Some(ProtocolError::ClosedCriticalStream)
        );
        assert_eq!(
            ProtocolError::from_h3_code(0x010b),
            Some(ProtocolError::RefusedStream)
        );
        assert_eq!(
            ProtocolError::from_h3_code(0x0200),
            Some(ProtocolError::CompressionError)
        );
        assert_eq!(ProtocolError::from_h3_code(0x9999), None);

        assert_eq!(
            StreamClientError::Canceled.to_protocol_error(),
            ProtocolError::Canceled
        );
        assert_eq!(
            StreamClientError::Internal.to_protocol_error(),
            ProtocolError::InternalError
        );
    }

    #[test]
    fn refused_returns_caller_payload_untouched() {
        let payload = PieceChain::single(Piece::from_static(b"untouched"));
        let err = Refused::new(RefuseReason::QueueFull, payload.clone());
        assert_eq!(err.reason, RefuseReason::QueueFull);
        assert_eq!(err.into_payload(), payload);
    }

    struct JsonFormatter;
    impl ErrorReplyFormatter for JsonFormatter {
        fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
            let mut headers = HeaderList::new();
            headers.push(
                KnownHeader::ContentType,
                HeaderValue::from_static("application/json").unwrap(),
            );
            ErrorReply {
                status: ctx.status,
                headers,
                body: PieceChain::single(Piece::from_static(b"{\"error\":true}")),
            }
        }
    }

    struct PanickingFormatter;
    impl ErrorReplyFormatter for PanickingFormatter {
        fn format_error(&self, _ctx: &ErrorReplyContext<'_>) -> ErrorReply {
            panic!("formatter exploded");
        }
    }

    struct BadStatusFormatter(u16);
    impl ErrorReplyFormatter for BadStatusFormatter {
        fn format_error(&self, _ctx: &ErrorReplyContext<'_>) -> ErrorReply {
            ErrorReply::status_only(self.0)
        }
    }

    struct ForbiddenHeaderFormatter(KnownHeader);
    impl ErrorReplyFormatter for ForbiddenHeaderFormatter {
        fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
            let mut reply = ErrorReply::status_only(ctx.status);
            reply
                .headers
                .push(self.0, HeaderValue::from_static("bad").unwrap());
            reply
        }
    }

    #[test]
    fn invoke_error_formatter_accepts_valid_and_falls_back_on_panic_or_invalid_reply() {
        let ctx = ErrorReplyContext {
            status: 413,
            origin: ServerErrorOrigin::HandlerFailed,
            version: Version::Http11,
            request_head: None,
        };

        let def = invoke_error_formatter(&DefaultErrorReplyFormatter, &ctx);
        assert_eq!(def.fallback, None);
        assert_eq!(def.reply.status, 413);
        assert!(def.reply.headers.is_empty());
        assert!(def.reply.body.is_empty());

        let ok = invoke_error_formatter(&JsonFormatter, &ctx);
        assert_eq!(ok.fallback, None);
        assert_eq!(ok.reply.status, 413);
        assert_eq!(
            ok.reply
                .headers
                .get_known(KnownHeader::ContentType)
                .map(HeaderValue::as_str),
            Some("application/json")
        );
        assert_eq!(ok.reply.body.len_bytes(), 14);

        let panicked = invoke_error_formatter(&PanickingFormatter, &ctx);
        assert_eq!(panicked.fallback, Some(ErrorFormatFallback::Panicked));
        assert_eq!(panicked.reply.status, 413);
        assert!(panicked.reply.headers.is_empty());
        assert!(panicked.reply.body.is_empty());

        for bad_status in [199, 200, 302, 399, 600, 999] {
            let res = invoke_error_formatter(&BadStatusFormatter(bad_status), &ctx);
            assert_eq!(
                res.fallback,
                Some(ErrorFormatFallback::InvalidStatus(bad_status))
            );
            assert_eq!(res.reply.status, 413);
            assert!(res.reply.body.is_empty());
        }

        for forbidden in [
            KnownHeader::ContentLength,
            KnownHeader::TransferEncoding,
            KnownHeader::Connection,
            KnownHeader::KeepAlive,
            KnownHeader::ProxyConnection,
            KnownHeader::Upgrade,
            KnownHeader::Te,
        ] {
            let res = invoke_error_formatter(&ForbiddenHeaderFormatter(forbidden), &ctx);
            assert_eq!(res.fallback, Some(ErrorFormatFallback::ForbiddenHeader));
            assert_eq!(res.reply.status, 413);
            assert!(res.reply.headers.is_empty());
        }
    }
}
