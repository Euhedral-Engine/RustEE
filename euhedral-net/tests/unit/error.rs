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
