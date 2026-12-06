//! HTTP `Range` / `Content-Range` response validation and exact body-length accounting.
//!
//! Enforces RFC 9110 section 14 response invariants for range requests:
//! - `206 Partial Content`: requires a single valid `Content-Range: bytes start-end/...`, enforces
//!   `start <= end`, `end < total` when known, overflow-safe `expected_len = end - start + 1`, and
//!   exact agreement with `Content-Length` whenever `Content-Length` is present.
//! - `200 OK` (server ignored `Range`): enforces caller-selected [`RangeFallbackPolicy`]
//!   ([`RangeFallbackPolicy::AcceptFullBody`] vs [`RangeFallbackPolicy::AbortOnFullBody`]).
//! - `416 Range Not Satisfiable`: parses optional `Content-Range: bytes */total` into
//!   [`RangeOutcome::Unsatisfiable`].
//! - [`BodyAccounting`]: detects truncated bodies (`EOF` before expected bytes) and framing
//!   overruns (bytes beyond `Content-Length` or unexpected trailing unread bytes on persistent
//!   connections).

use std::error::Error;
use std::fmt;

use crate::message::{
    ByteRange, ContentRange, HeaderList, KnownHeader, RangeError, parse_content_range,
};

/// Policy for handling a `200 OK` full-representation response when the client sent a `Range`
/// header.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum RangeFallbackPolicy {
    /// Deliver the `200 OK` full representation incrementally, marking
    /// [`RangeOutcome::IgnoredFullBody`].
    #[default]
    AcceptFullBody = 0,
    /// Immediately reject `200 OK` with [`RangeValidationError::RangeIgnoredByServer`] without
    /// reading the full body.
    AbortOnFullBody = 1,
}

impl RangeFallbackPolicy {
    /// Total number of [`RangeFallbackPolicy`] variants.
    pub const COUNT: usize = 2;

    /// Decodes a [`RangeFallbackPolicy`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::AcceptFullBody),
            1 => Some(Self::AbortOnFullBody),
            _ => None,
        }
    }
}

/// Validated outcome of [`validate_range_response`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeOutcome {
    /// No `Range` header was requested; standard response handling applies.
    NotRequested,
    /// Server returned `206 Partial Content` with a valid `Content-Range` matching any present
    /// `Content-Length`.
    Partial {
        start: u64,
        end: u64,
        complete_length: Option<u64>,
        /// Exact expected partial body length (`end - start + 1`, checked against overflow).
        expected_body_len: u64,
    },
    /// Server returned `200 OK` (ignoring `Range`) and [`RangeFallbackPolicy::AcceptFullBody`]
    /// allowed delivering the full body.
    IgnoredFullBody,
    /// Server returned `416 Range Not Satisfiable` with optional `Content-Range: bytes */total`.
    Unsatisfiable { complete_length: Option<u64> },
    /// Server returned another status (e.g. `304`, `404`, `500`) where partial-content framing
    /// does not apply.
    OtherStatus { status: u16 },
}

/// Why a response to a `Range` request failed validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeValidationError {
    /// Server responded `206 Partial Content` without a `Content-Range` header.
    MissingContentRange,
    /// Response carried multiple `Content-Range` headers.
    DuplicateContentRange,
    /// `Content-Range` syntax or semantic bounds failed validation.
    InvalidContentRange(RangeError),
    /// `Content-Range` variant did not match status (`bytes */N` on `206`, or `bytes a-b/N` on
    /// `416`).
    UnexpectedContentRangeForm,
    /// Computing `end - start + 1` overflowed `u64` (e.g. `bytes 0-18446744073709551615/*`).
    RangeLengthOverflow,
    /// `Content-Length` header was malformed or had conflicting duplicate values.
    InvalidContentLength,
    /// `Content-Length` disagreed with `Content-Range` span `end - start + 1`.
    ContentLengthMismatch { expected: u64, actual: u64 },
    /// Server responded `200 OK` to a `Range` request while
    /// [`RangeFallbackPolicy::AbortOnFullBody`] was configured.
    RangeIgnoredByServer,
}

impl fmt::Display for RangeValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::MissingContentRange => {
                f.write_str("206 Partial Content response missing Content-Range header")
            }
            Self::DuplicateContentRange => {
                f.write_str("response contained duplicate Content-Range headers")
            }
            Self::InvalidContentRange(err) => write!(f, "invalid Content-Range header: {err}"),
            Self::UnexpectedContentRangeForm => {
                f.write_str("Content-Range form does not match HTTP status code")
            }
            Self::RangeLengthOverflow => {
                f.write_str("Content-Range byte span length overflows u64")
            }
            Self::InvalidContentLength => {
                f.write_str("response contained malformed or conflicting Content-Length")
            }
            Self::ContentLengthMismatch { expected, actual } => write!(
                f,
                "206 Content-Length ({actual}) does not match Content-Range span length ({expected})"
            ),
            Self::RangeIgnoredByServer => {
                f.write_str("server returned 200 OK ignoring Range header (AbortOnFullBody)")
            }
        }
    }
}

impl Error for RangeValidationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidContentRange(err) => Some(err),
            _ => None,
        }
    }
}

/// Validates response headers against a caller's optional [`ByteRange`] request and
/// [`RangeFallbackPolicy`].
pub fn validate_range_response(
    requested: Option<ByteRange>,
    fallback: RangeFallbackPolicy,
    status: u16,
    headers: &HeaderList,
) -> Result<RangeOutcome, RangeValidationError> {
    if requested.is_none() {
        return Ok(RangeOutcome::NotRequested);
    }

    match status {
        206 => validate_206(headers),
        200 => match fallback {
            RangeFallbackPolicy::AcceptFullBody => Ok(RangeOutcome::IgnoredFullBody),
            RangeFallbackPolicy::AbortOnFullBody => Err(RangeValidationError::RangeIgnoredByServer),
        },
        416 => validate_416(headers),
        _ => Ok(RangeOutcome::OtherStatus { status }),
    }
}

fn validate_206(headers: &HeaderList) -> Result<RangeOutcome, RangeValidationError> {
    let mut range_iter = headers.get_all_known(KnownHeader::ContentRange);
    let Some(first) = range_iter.next() else {
        return Err(RangeValidationError::MissingContentRange);
    };
    if range_iter.next().is_some() {
        return Err(RangeValidationError::DuplicateContentRange);
    }

    let parsed =
        parse_content_range(first.as_bytes()).map_err(RangeValidationError::InvalidContentRange)?;
    let ContentRange::Satisfied {
        start,
        end,
        complete_length,
    } = parsed
    else {
        return Err(RangeValidationError::UnexpectedContentRangeForm);
    };

    let expected_body_len = end
        .checked_sub(start)
        .and_then(|diff| diff.checked_add(1))
        .ok_or(RangeValidationError::RangeLengthOverflow)?;

    if let Some(actual_len) = parse_consistent_content_length(headers)?
        && actual_len != expected_body_len
    {
        return Err(RangeValidationError::ContentLengthMismatch {
            expected: expected_body_len,
            actual: actual_len,
        });
    }

    Ok(RangeOutcome::Partial {
        start,
        end,
        complete_length,
        expected_body_len,
    })
}

fn validate_416(headers: &HeaderList) -> Result<RangeOutcome, RangeValidationError> {
    let mut range_iter = headers.get_all_known(KnownHeader::ContentRange);
    let Some(first) = range_iter.next() else {
        return Ok(RangeOutcome::Unsatisfiable {
            complete_length: None,
        });
    };
    if range_iter.next().is_some() {
        return Err(RangeValidationError::DuplicateContentRange);
    }
    let parsed =
        parse_content_range(first.as_bytes()).map_err(RangeValidationError::InvalidContentRange)?;
    match parsed {
        ContentRange::Unsatisfied { complete_length } => Ok(RangeOutcome::Unsatisfiable {
            complete_length: Some(complete_length),
        }),
        ContentRange::Satisfied { .. } => Err(RangeValidationError::UnexpectedContentRangeForm),
    }
}

fn parse_consistent_content_length(
    headers: &HeaderList,
) -> Result<Option<u64>, RangeValidationError> {
    let mut agreed: Option<u64> = None;
    for field in headers.get_all_known(KnownHeader::ContentLength) {
        let value = parse_decimal_u64(field.as_bytes())?;
        match agreed {
            None => agreed = Some(value),
            Some(prev) if prev == value => {}
            Some(_) => return Err(RangeValidationError::InvalidContentLength),
        }
    }
    Ok(agreed)
}

fn parse_decimal_u64(raw: &[u8]) -> Result<u64, RangeValidationError> {
    let mut bytes = raw;
    while let Some(&b) = bytes.first() {
        if b == b' ' || b == b'\t' {
            bytes = &bytes[1..];
        } else {
            break;
        }
    }
    while let Some(&b) = bytes.last() {
        if b == b' ' || b == b'\t' {
            bytes = &bytes[..bytes.len() - 1];
        } else {
            break;
        }
    }
    if bytes.is_empty() || !bytes.iter().all(|b| b.is_ascii_digit()) {
        return Err(RangeValidationError::InvalidContentLength);
    }
    let mut acc = 0u64;
    for &b in bytes {
        acc = acc
            .checked_mul(10)
            .and_then(|v| v.checked_add(u64::from(b - b'0')))
            .ok_or(RangeValidationError::InvalidContentLength)?;
    }
    Ok(acc)
}

/// Progress reported by [`BodyAccounting::record_bytes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyProgress {
    /// Fixed-length body still requires `remaining` additional bytes.
    Incomplete { received: u64, remaining: u64 },
    /// Fixed-length body reached its exact expected byte count.
    Complete { received: u64 },
    /// Unbounded body (chunked or read-to-close) recorded `received` bytes so far.
    Unbounded { received: u64 },
}

/// Disposition of unread bytes remaining in a non-pipelined client socket read buffer after a
/// fixed-length response body completes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrailingDisposition {
    /// Zero trailing bytes remain; the connection may proceed to `into_clean_idle`.
    Clean,
    /// Extra trailing bytes remain while `strict_framing_overrun == false`; deliver the exact
    /// expected body and force dirty closure so the connection is never pooled.
    DirtyCloseOnly,
}

/// Framing violation detected by [`BodyAccounting`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyAccountingError {
    /// Transport hit EOF before all `expected` bytes arrived.
    TruncatedBody { expected: u64, received: u64 },
    /// More bytes arrived than permitted by `Content-Length` (or trailing bytes arrived under
    /// `strict_framing_overrun`).
    FramingOverrun { expected: u64, received: u64 },
    /// Total received byte count overflowed `u64`.
    ByteCountOverflow,
}

impl fmt::Display for BodyAccountingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TruncatedBody { expected, received } => write!(
                f,
                "truncated response body: expected {expected} bytes, received {received}"
            ),
            Self::FramingOverrun { expected, received } => write!(
                f,
                "response body framing overrun: expected {expected} bytes, observed {received}"
            ),
            Self::ByteCountOverflow => f.write_str("response body byte count overflowed u64"),
        }
    }
}

impl Error for BodyAccountingError {}

/// Incremental response body byte counter enforcing short-body truncation and framing-overrun
/// detection for fixed-length (`Content-Length` / `206 Content-Range`) and unbounded responses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyAccounting {
    expected: Option<u64>,
    received: u64,
    strict_framing_overrun: bool,
}

impl BodyAccounting {
    /// Creates an accounting tracker for a fixed-length body expecting `expected` bytes.
    #[inline]
    pub const fn with_expected(expected: u64, strict_framing_overrun: bool) -> Self {
        Self {
            expected: Some(expected),
            received: 0,
            strict_framing_overrun,
        }
    }

    /// Creates an accounting tracker for an unbounded body (chunked or read-to-close).
    #[inline]
    pub const fn unbounded() -> Self {
        Self {
            expected: None,
            received: 0,
            strict_framing_overrun: false,
        }
    }

    /// Returns the expected body length, if fixed.
    #[inline]
    pub const fn expected(&self) -> Option<u64> {
        self.expected
    }

    /// Returns total bytes received so far.
    #[inline]
    pub const fn received(&self) -> u64 {
        self.received
    }

    /// Returns remaining expected bytes, or `None` for an unbounded body.
    #[inline]
    pub const fn remaining(&self) -> Option<u64> {
        match self.expected {
            Some(exp) => Some(exp.saturating_sub(self.received)),
            None => None,
        }
    }

    /// Returns `true` when a fixed-length body has received its exact expected byte count.
    #[inline]
    pub const fn is_complete(&self) -> bool {
        match self.expected {
            Some(exp) => self.received == exp,
            None => false,
        }
    }

    /// Records `len` incoming body bytes, refusing any overrun past `expected`.
    pub fn record_bytes(&mut self, len: u64) -> Result<BodyProgress, BodyAccountingError> {
        let next = self
            .received
            .checked_add(len)
            .ok_or(BodyAccountingError::ByteCountOverflow)?;

        if let Some(exp) = self.expected {
            if next > exp {
                return Err(BodyAccountingError::FramingOverrun {
                    expected: exp,
                    received: next,
                });
            }
            self.received = next;
            if next == exp {
                return Ok(BodyProgress::Complete { received: next });
            }
            return Ok(BodyProgress::Incomplete {
                received: next,
                remaining: exp - next,
            });
        }

        self.received = next;
        Ok(BodyProgress::Unbounded { received: next })
    }

    /// Checks whether EOF at the current byte count is valid or a truncated body.
    pub fn finish_eof(&self) -> Result<u64, BodyAccountingError> {
        if let Some(exp) = self.expected
            && self.received < exp
        {
            return Err(BodyAccountingError::TruncatedBody {
                expected: exp,
                received: self.received,
            });
        }
        Ok(self.received)
    }

    /// Classifies `unread_bytes` left in the read buffer after body completion.
    ///
    /// When `unread_bytes == 0`, returns [`TrailingDisposition::Clean`]. When `unread_bytes > 0`,
    /// fails with [`BodyAccountingError::FramingOverrun`] if `strict_framing_overrun` is enabled
    /// or returns [`TrailingDisposition::DirtyCloseOnly`] so the caller closes the socket without
    /// returning it to the connection pool.
    pub fn classify_trailing_bytes(
        &self,
        unread_bytes: usize,
    ) -> Result<TrailingDisposition, BodyAccountingError> {
        if unread_bytes == 0 {
            return Ok(TrailingDisposition::Clean);
        }
        if self.strict_framing_overrun {
            let expected = self.expected.unwrap_or(self.received);
            return Err(BodyAccountingError::FramingOverrun {
                expected,
                received: expected.saturating_add(unread_bytes as u64),
            });
        }
        Ok(TrailingDisposition::DirtyCloseOnly)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/client/range.rs"]
mod tests;
