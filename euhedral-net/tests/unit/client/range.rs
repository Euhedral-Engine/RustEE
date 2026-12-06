use crate::message::{ByteRange, HeaderList, HeaderValue, KnownHeader, RangeError};

use super::{
    BodyAccounting, BodyAccountingError, BodyProgress, RangeFallbackPolicy, RangeOutcome,
    RangeValidationError, TrailingDisposition, validate_range_response,
};

#[test]
fn range_fallback_policy_discriminants_round_trip() {
    for raw in 0..RangeFallbackPolicy::COUNT as u8 {
        let v = RangeFallbackPolicy::from_u8(raw).expect("valid discriminant");
        assert_eq!(v as u8, raw);
    }
    assert_eq!(
        RangeFallbackPolicy::from_u8(RangeFallbackPolicy::COUNT as u8),
        None
    );
}

#[test]
fn validate_206_valid_mismatch_missing_bounds_and_u64_max_overflow() {
    let req = Some(ByteRange::from_to(0, 99).unwrap());

    // Valid 206 with matching Content-Length.
    let mut ok_headers = HeaderList::new();
    ok_headers.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 0-99/1000").unwrap(),
    );
    ok_headers.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("100").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AbortOnFullBody, 206, &ok_headers),
        Ok(RangeOutcome::Partial {
            start: 0,
            end: 99,
            complete_length: Some(1000),
            expected_body_len: 100,
        })
    );

    // Valid 206 with unknown complete length `/*` and no Content-Length (e.g. chunked).
    let mut star_headers = HeaderList::new();
    star_headers.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 10-19/*").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AcceptFullBody, 206, &star_headers),
        Ok(RangeOutcome::Partial {
            start: 10,
            end: 19,
            complete_length: None,
            expected_body_len: 10,
        })
    );

    // Content-Length mismatch -> ContentLengthMismatch.
    let mut mismatch = HeaderList::new();
    mismatch.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 0-99/1000").unwrap(),
    );
    mismatch.push(
        KnownHeader::ContentLength,
        HeaderValue::from_static("99").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AcceptFullBody, 206, &mismatch),
        Err(RangeValidationError::ContentLengthMismatch {
            expected: 100,
            actual: 99,
        })
    );

    // Missing Content-Range on 206 -> MissingContentRange.
    assert_eq!(
        validate_range_response(
            req,
            RangeFallbackPolicy::AcceptFullBody,
            206,
            &HeaderList::new()
        ),
        Err(RangeValidationError::MissingContentRange)
    );

    // end >= total -> InvalidContentRange(RangeExceedsCompleteLength).
    let mut out_of_bounds = HeaderList::new();
    out_of_bounds.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 0-100/100").unwrap(),
    );
    assert_eq!(
        validate_range_response(
            req,
            RangeFallbackPolicy::AcceptFullBody,
            206,
            &out_of_bounds
        ),
        Err(RangeValidationError::InvalidContentRange(
            RangeError::RangeExceedsCompleteLength
        ))
    );

    // u64::MAX span (0..=u64::MAX -> length u64::MAX + 1) -> RangeLengthOverflow without panic!
    let mut overflow = HeaderList::new();
    overflow.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 0-18446744073709551615/*").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AcceptFullBody, 206, &overflow),
        Err(RangeValidationError::RangeLengthOverflow)
    );

    // Single byte at u64::MAX (u64::MAX..=u64::MAX -> length 1) is valid and does not overflow!
    let mut max_single = HeaderList::new();
    max_single.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 18446744073709551615-18446744073709551615/*").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AcceptFullBody, 206, &max_single),
        Ok(RangeOutcome::Partial {
            start: u64::MAX,
            end: u64::MAX,
            complete_length: None,
            expected_body_len: 1,
        })
    );
}

#[test]
fn validate_200_fallback_416_and_unrequested_range() {
    let req = Some(ByteRange::from(100));
    let empty = HeaderList::new();

    // No range requested -> NotRequested regardless of status.
    assert_eq!(
        validate_range_response(None, RangeFallbackPolicy::AbortOnFullBody, 200, &empty),
        Ok(RangeOutcome::NotRequested)
    );

    // 200 under AcceptFullBody vs AbortOnFullBody.
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AcceptFullBody, 200, &empty),
        Ok(RangeOutcome::IgnoredFullBody)
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AbortOnFullBody, 200, &empty),
        Err(RangeValidationError::RangeIgnoredByServer)
    );

    // 416 without Content-Range -> complete_length: None.
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AbortOnFullBody, 416, &empty),
        Ok(RangeOutcome::Unsatisfiable {
            complete_length: None,
        })
    );

    // 416 with Content-Range: bytes */512 -> complete_length: Some(512).
    let mut cr416 = HeaderList::new();
    cr416.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes */512").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AbortOnFullBody, 416, &cr416),
        Ok(RangeOutcome::Unsatisfiable {
            complete_length: Some(512),
        })
    );

    // 416 with Satisfied form is rejected.
    let mut bad416 = HeaderList::new();
    bad416.push(
        KnownHeader::ContentRange,
        HeaderValue::from_static("bytes 0-10/512").unwrap(),
    );
    assert_eq!(
        validate_range_response(req, RangeFallbackPolicy::AbortOnFullBody, 416, &bad416),
        Err(RangeValidationError::UnexpectedContentRangeForm)
    );
}

#[test]
fn body_accounting_detects_truncation_overrun_and_trailing_bytes() {
    // Short body triggers TruncatedBody on EOF.
    let mut short = BodyAccounting::with_expected(10, false);
    assert_eq!(
        short.record_bytes(4),
        Ok(BodyProgress::Incomplete {
            received: 4,
            remaining: 6,
        })
    );
    assert!(!short.is_complete());
    assert_eq!(
        short.finish_eof(),
        Err(BodyAccountingError::TruncatedBody {
            expected: 10,
            received: 4,
        })
    );

    // Exact completion + clean vs dirty trailing bytes.
    assert_eq!(
        short.record_bytes(6),
        Ok(BodyProgress::Complete { received: 10 })
    );
    assert!(short.is_complete());
    assert_eq!(short.finish_eof(), Ok(10));
    assert_eq!(
        short.classify_trailing_bytes(0),
        Ok(TrailingDisposition::Clean)
    );
    assert_eq!(
        short.classify_trailing_bytes(5),
        Ok(TrailingDisposition::DirtyCloseOnly)
    );

    // Overrun beyond expected fails immediately without corrupting received count.
    assert_eq!(
        short.record_bytes(1),
        Err(BodyAccountingError::FramingOverrun {
            expected: 10,
            received: 11,
        })
    );
    assert_eq!(short.received(), 10);

    // Strict framing overrun mode rejects unread trailing bytes as FramingOverrun.
    let mut strict = BodyAccounting::with_expected(8, true);
    assert_eq!(
        strict.record_bytes(8),
        Ok(BodyProgress::Complete { received: 8 })
    );
    assert_eq!(
        strict.classify_trailing_bytes(3),
        Err(BodyAccountingError::FramingOverrun {
            expected: 8,
            received: 11,
        })
    );

    // Unbounded body accounting tracks arbitrary length and rejects u64 overflow.
    let mut unbounded = BodyAccounting::unbounded();
    assert_eq!(unbounded.expected(), None);
    assert_eq!(unbounded.remaining(), None);
    assert_eq!(
        unbounded.record_bytes(u64::MAX),
        Ok(BodyProgress::Unbounded { received: u64::MAX })
    );
    assert_eq!(
        unbounded.record_bytes(1),
        Err(BodyAccountingError::ByteCountOverflow)
    );
    assert_eq!(unbounded.finish_eof(), Ok(u64::MAX));
}
