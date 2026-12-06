use std::num::NonZeroU64;
use std::time::Duration;

use crate::piece::Piece;

use super::{
    Authority, AuthorityError, ByteRange, ContentRange, HeaderError, HeaderList, HeaderName,
    HeaderValue, KnownHeader, Method, RangeError, RequestHead, RetryAfter, RetryAfterError, Scheme,
    Version, is_tchar, parse_content_range, parse_range_header, parse_retry_after,
};

#[test]
fn version_and_scheme_discriminants_round_trip() {
    for v in [
        Version::Http10,
        Version::Http11,
        Version::Http2,
        Version::Http3,
    ] {
        assert_eq!(Version::from_u8(v as u8), Some(v));
    }
    assert_eq!(Version::from_u8(4), None);
    assert_eq!(Version::Http2.as_str(), "HTTP/2");
    assert_eq!(Version::Http3.as_str(), "HTTP/3");

    for s in [Scheme::Http, Scheme::Https] {
        assert_eq!(Scheme::from_u8(s as u8), Some(s));
        assert_eq!(
            Scheme::from_bytes_ignore_ascii_case(s.as_str().to_ascii_uppercase().as_bytes()),
            Some(s)
        );
    }
    assert_eq!(Scheme::from_u8(2), None);
    assert_eq!(Scheme::Http.default_port(), 80);
    assert_eq!(Scheme::Https.default_port(), 443);
}

#[test]
fn known_header_table_is_complete_consistent_and_case_insensitive() {
    for raw in 0..KnownHeader::COUNT as u8 {
        let header = KnownHeader::from_u8(raw).expect("valid discriminant");
        assert_eq!(header as u8, raw);
        let wire = header.as_str();
        assert!(!wire.is_empty());
        assert!(
            wire.bytes().all(|b| is_tchar(b) && !b.is_ascii_uppercase()),
            "known header {wire} must be lowercase ASCII tchar"
        );
        assert_eq!(
            KnownHeader::from_lowercase_bytes(wire.as_bytes()),
            Some(header)
        );
        assert_eq!(
            KnownHeader::from_bytes_ignore_ascii_case(wire.to_ascii_uppercase().as_bytes()),
            Some(header)
        );
    }
    assert_eq!(KnownHeader::from_u8(KnownHeader::COUNT as u8), None);
    assert_eq!(
        KnownHeader::from_bytes_ignore_ascii_case(b"x-unknown-header"),
        None
    );
    assert!(KnownHeader::Authorization.is_sensitive_by_default());
    assert!(KnownHeader::Cookie.is_sensitive_by_default());
    assert!(!KnownHeader::Host.is_sensitive_by_default());
}

#[test]
fn header_name_value_and_list_enforce_rfc9110_and_preserve_capacity() {
    assert_eq!(
        HeaderName::from_bytes(b"Content-Type").expect("known"),
        HeaderName::Known(KnownHeader::ContentType)
    );
    let custom = HeaderName::from_bytes(b"X-Custom-Token").expect("custom");
    assert_eq!(custom.as_str(), "x-custom-token");

    // Zero-copy lowercase piece reuse.
    let piece = Piece::from_static(b"x-zero-copy");
    let addr = piece.as_slice().as_ptr().addr();
    let name = HeaderName::from_piece(piece).expect("valid");
    match &name {
        HeaderName::Custom(stored) => assert_eq!(stored.as_bytes().as_ptr().addr(), addr),
        HeaderName::Known(_) => panic!("expected custom header"),
    }

    // Known names always promote to HeaderName::Known regardless of case or constructor,
    // and invalid / non-UTF-8 / pseudo-header bytes are refused.
    assert_eq!(
        HeaderName::from_piece(Piece::from_static(b"content-length")).expect("known"),
        HeaderName::Known(KnownHeader::ContentLength)
    );
    assert_eq!(
        HeaderName::from_static("TRANSFER-ENCODING").expect("known"),
        HeaderName::Known(KnownHeader::TransferEncoding)
    );
    assert_eq!(
        HeaderName::from_bytes(b":path"),
        Err(HeaderError::InvalidName)
    );
    assert_eq!(
        HeaderName::from_bytes(&[0xff, 0xfe]),
        Err(HeaderError::InvalidName)
    );

    // Invalid names.
    assert_eq!(HeaderName::from_bytes(b""), Err(HeaderError::InvalidName));
    assert_eq!(
        HeaderName::from_bytes(b"Bad Name"),
        Err(HeaderError::InvalidName)
    );
    assert_eq!(
        HeaderName::from_bytes(b"Bad:Name"),
        Err(HeaderError::InvalidName)
    );
    assert_eq!(
        HeaderName::from_bytes(b"Bad\r\nName"),
        Err(HeaderError::InvalidName)
    );

    // Values: HTAB and 0x20..=0x7E allowed; CTL and >=0x7F rejected.
    let val = HeaderValue::from_static("a\tb ~")
        .expect("valid")
        .with_sensitive(true);
    assert!(val.is_sensitive());
    assert_eq!(val.as_str(), "a\tb ~");
    assert_eq!(
        HeaderValue::from_bytes(b"bad\r\nvalue"),
        Err(HeaderError::InvalidValue)
    );
    assert_eq!(
        HeaderValue::from_bytes(&[0x7f]),
        Err(HeaderError::InvalidValue)
    );
    assert_eq!(
        HeaderValue::from_bytes(&[0x80]),
        Err(HeaderError::InvalidValue)
    );
    assert_eq!(
        HeaderValue::from_bytes(&[0x00]),
        Err(HeaderError::InvalidValue)
    );

    // HeaderList operations + capacity-preserving clear().
    let mut list = HeaderList::with_capacity(8);
    list.push(
        KnownHeader::Host,
        HeaderValue::from_static("example.com").unwrap(),
    );
    list.push(
        KnownHeader::Accept,
        HeaderValue::from_static("text/plain").unwrap(),
    );
    list.push(
        KnownHeader::Accept,
        HeaderValue::from_static("application/json").unwrap(),
    );
    list.push(custom.clone(), HeaderValue::from_static("42").unwrap());

    assert_eq!(list.len(), 4);
    assert!(list.contains_known(KnownHeader::Host));
    assert_eq!(
        list.get_str("HOST").map(HeaderValue::as_str),
        Some("example.com")
    );
    let accepts: Vec<&str> = list
        .get_all_known(KnownHeader::Accept)
        .map(HeaderValue::as_str)
        .collect();
    assert_eq!(accepts, vec!["text/plain", "application/json"]);

    list.remove_all_known(KnownHeader::Accept);
    assert_eq!(list.len(), 2);
    assert!(!list.contains_known(KnownHeader::Accept));

    let cap = list.capacity();
    assert!(cap >= 8);
    list.clear();
    assert!(list.is_empty());
    assert_eq!(list.capacity(), cap);
}

#[test]
fn authority_parses_reg_name_ipv4_ipv6_and_rejects_bad_inputs() {
    let a = Authority::parse_static("example.com:8443").expect("valid");
    assert_eq!(a.host(), "example.com");
    assert_eq!(a.port(), Some(8443));
    assert_eq!(a.effective_port(Scheme::Https), 8443);

    let b = Authority::parse_static("127.0.0.1").expect("valid");
    assert_eq!(b.host(), "127.0.0.1");
    assert_eq!(b.port(), None);
    assert_eq!(b.effective_port(Scheme::Http), 80);

    let c = Authority::parse_static("[::1]:443").expect("valid");
    assert_eq!(c.host(), "[::1]");
    assert_eq!(c.host_unbracketed(), "::1");
    assert_eq!(c.port(), Some(443));

    assert_eq!(Authority::parse_static(""), Err(AuthorityError::Empty));
    assert_eq!(
        Authority::parse_static("example.com:"),
        Err(AuthorityError::InvalidPort)
    );
    assert_eq!(
        Authority::parse_static("example.com:65536"),
        Err(AuthorityError::InvalidPort)
    );
    assert_eq!(
        Authority::parse_static("bad%20host"),
        Err(AuthorityError::InvalidHost)
    );
    assert_eq!(
        Authority::parse_static("[not-ipv6]:80"),
        Err(AuthorityError::InvalidHost)
    );
}

#[test]
fn range_and_content_range_parsers_enforce_rfc9110() {
    let parsed = parse_range_header(b"bytes=0-499, 500-, -100").expect("valid");
    assert_eq!(
        parsed,
        vec![
            ByteRange::FromTo { start: 0, end: 499 },
            ByteRange::From { start: 500 },
            ByteRange::Suffix {
                len: NonZeroU64::new(100).unwrap()
            },
        ]
    );
    assert_eq!(parsed[0].to_string(), "bytes=0-499");
    assert_eq!(parsed[1].to_string(), "bytes=500-");
    assert_eq!(parsed[2].to_string(), "bytes=-100");

    let req = RequestHead::new(Method::Get, Piece::from_static(b"/obj")).with_range(parsed[0]);
    assert_eq!(
        req.headers
            .get_known(KnownHeader::Range)
            .map(HeaderValue::as_str),
        Some("bytes=0-499")
    );

    assert_eq!(
        parse_range_header(b"items=0-5"),
        Err(RangeError::UnsupportedUnit)
    );
    assert_eq!(parse_range_header(b"bytes="), Err(RangeError::Malformed));
    assert_eq!(parse_range_header(b"bytes=-"), Err(RangeError::Malformed));
    assert_eq!(
        parse_range_header(b"bytes=0-1,"),
        Err(RangeError::Malformed)
    );
    assert_eq!(
        parse_range_header(b"bytes=10-5"),
        Err(RangeError::InvertedRange)
    );
    assert_eq!(
        parse_range_header(b"bytes=-0"),
        Err(RangeError::ZeroSuffixLength)
    );
    assert_eq!(
        parse_range_header(b"bytes=0-99999999999999999999999"),
        Err(RangeError::Overflow)
    );

    let cr = parse_content_range(b"bytes 0-499/1234").expect("valid");
    assert_eq!(
        cr,
        ContentRange::Satisfied {
            start: 0,
            end: 499,
            complete_length: Some(1234),
        }
    );
    assert_eq!(cr.to_string(), "bytes 0-499/1234");
    assert_eq!(cr.to_header_value().as_str(), "bytes 0-499/1234");

    let unknown = parse_content_range(b"bytes 0-499/*").expect("valid");
    assert_eq!(
        unknown,
        ContentRange::Satisfied {
            start: 0,
            end: 499,
            complete_length: None,
        }
    );
    assert_eq!(unknown.to_string(), "bytes 0-499/*");

    let unsat = parse_content_range(b"bytes */1234").expect("valid");
    assert_eq!(
        unsat,
        ContentRange::Unsatisfied {
            complete_length: 1234
        }
    );
    assert_eq!(unsat.to_string(), "bytes */1234");

    assert_eq!(
        parse_content_range(b"bytes */*"),
        Err(RangeError::Malformed)
    );
    assert_eq!(
        parse_content_range(b"bytes 10-5/20"),
        Err(RangeError::InvertedRange)
    );
    assert_eq!(
        parse_content_range(b"bytes 0-20/20"),
        Err(RangeError::RangeExceedsCompleteLength)
    );
    assert_eq!(
        parse_content_range(b"items 0-5/10"),
        Err(RangeError::UnsupportedUnit)
    );
}

#[test]
fn retry_after_parses_delta_seconds_and_imf_fixdate_with_leap_years() {
    let delta = parse_retry_after(b" 120 \t").expect("valid delta");
    assert_eq!(delta, RetryAfter::DelaySeconds(120));
    assert_eq!(delta.as_delay_duration(), Some(Duration::from_secs(120)));

    let zero = parse_retry_after(b"0").expect("zero delta");
    assert_eq!(zero, RetryAfter::DelaySeconds(0));

    // Unix epoch start.
    assert_eq!(
        parse_retry_after(b"Thu, 01 Jan 1970 00:00:00 GMT"),
        Ok(RetryAfter::HttpDate(0))
    );
    // RFC 9110 example date: Sun, 06 Nov 1994 08:49:37 GMT == 784111777.
    assert_eq!(
        parse_retry_after(b"Sun, 06 Nov 1994 08:49:37 GMT"),
        Ok(RetryAfter::HttpDate(784_111_777))
    );
    // Leap day in leap year 2000 (divisible by 400) and 2024.
    assert!(parse_retry_after(b"Tue, 29 Feb 2000 00:00:00 GMT").is_ok());
    assert!(parse_retry_after(b"Thu, 29 Feb 2024 12:30:45 GMT").is_ok());

    // Reject non-leap Feb 29 (2023 and 2100).
    assert_eq!(
        parse_retry_after(b"Wed, 29 Feb 2023 00:00:00 GMT"),
        Err(RetryAfterError::InvalidDate)
    );
    assert_eq!(
        parse_retry_after(b"Mon, 29 Feb 2100 00:00:00 GMT"),
        Err(RetryAfterError::InvalidDate)
    );
    // Reject mismatched weekday.
    assert_eq!(
        parse_retry_after(b"Mon, 06 Nov 1994 08:49:37 GMT"),
        Err(RetryAfterError::WeekdayMismatch)
    );
    // Reject pre-epoch date, invalid time, non-GMT, negative delta, empty, overflow.
    assert_eq!(
        parse_retry_after(b"Wed, 31 Dec 1969 23:59:59 GMT"),
        Err(RetryAfterError::PreEpochDate)
    );
    assert_eq!(
        parse_retry_after(b"Sun, 06 Nov 1994 24:00:00 GMT"),
        Err(RetryAfterError::InvalidDate)
    );
    assert_eq!(
        parse_retry_after(b"Sun, 06 Nov 1994 08:49:37 UTC"),
        Err(RetryAfterError::Malformed)
    );
    assert_eq!(parse_retry_after(b"-5"), Err(RetryAfterError::Malformed));
    assert_eq!(parse_retry_after(b"   "), Err(RetryAfterError::Empty));
    assert_eq!(
        parse_retry_after(b"99999999999999999999999999"),
        Err(RetryAfterError::Overflow)
    );
}
