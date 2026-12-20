//! Caller-supplied HTTP client retry policy hook, structural replay/deadline guards, header
//! replacement, and bounded HTTP/1.1 retry-drain decision helpers.
//!
//! This module implements zero built-in retry schedules, status lists, or retry counts. Instead,
//! it parses wire signals (such as RFC 9110 `Retry-After`) and hands complete factual context to
//! the caller's [`RetryPolicy`], while structurally enforcing:
//! - **Non-replayable refusal:** Even if a caller policy returns [`RetryDecision::Retry`] when
//!   `ctx.body_replayable == false`, [`evaluate_retry`] refuses with
//!   [`RetryAction::RefusedNotReplayable`] without mutating the request.
//! - **Deadline guard:** If `ctx.remaining_deadline` is `Some(rem)` and `delay >= rem`,
//!   [`evaluate_retry`] returns [`RetryAction::DeadlineExceeded`] immediately without mutating the
//!   request or arming a doomed timer.
//! - **Header replacement (zero duplicate credentials):** When `header_updates: Some(updates)` is
//!   returned, all prior fields matching any `HeaderName` in `updates` are removed before appending
//!   `updates`.
//! - **Bounded HTTP/1.1 retry drain:** [`should_drain_h1_for_retry`] permits draining an error
//!   response body to reuse an HTTP/1.1 socket only when the remaining length is known and within
//!   `max_retry_drain_bytes` (default [`DEFAULT_MAX_RETRY_DRAIN_BYTES`]).

use std::error::Error;
use std::fmt;
use std::time::Duration;

use crate::error::ProtocolError;
use crate::message::{HeaderList, KnownHeader, Method, RequestHead, RetryAfter, parse_retry_after};

/// Default maximum unread HTTP/1.1 error response body bytes drained to keep a socket pooled on
/// retry (`64 KiB`).
pub const DEFAULT_MAX_RETRY_DRAIN_BYTES: u64 = 65_536;

/// Lifecycle stage of a client call where a transport or protocol failure occurred.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RetryCallStage {
    /// Resolving DNS records for the destination host.
    ResolveDns = 0,
    /// Establishing the TCP or QUIC transport connection.
    Connect = 1,
    /// Performing the TLS handshake.
    TlsHandshake = 2,
    /// Writing the request head.
    SendHead = 3,
    /// Streaming request body pieces.
    SendBody = 4,
    /// Reading the response head (and interim `1xx` heads).
    ReceiveHead = 5,
    /// Reading response body pieces.
    ReceiveBody = 6,
}

impl RetryCallStage {
    /// Total number of [`RetryCallStage`] variants.
    pub const COUNT: usize = 7;

    /// Decodes a [`RetryCallStage`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::ResolveDns),
            1 => Some(Self::Connect),
            2 => Some(Self::TlsHandshake),
            3 => Some(Self::SendHead),
            4 => Some(Self::SendBody),
            5 => Some(Self::ReceiveHead),
            6 => Some(Self::ReceiveBody),
            _ => None,
        }
    }
}

/// Factual transport or protocol error detail supplied in [`RetryTrigger::Transport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransportFailure {
    /// DNS resolution failed.
    Dns,
    /// TCP or QUIC connection establishment failed.
    Connect,
    /// TLS handshake or record verification failed.
    Tls,
    /// Peer closed the transport before completing the exchange.
    PeerClosed,
    /// Underlying socket I/O operation failed.
    Io,
    /// A stage or connection operation timed out.
    TimedOut,
    /// HTTP/2 or HTTP/3 stream/connection protocol error.
    Protocol(ProtocolError),
    /// Peer sent `GOAWAY` rejecting this stream unprocessed.
    GoAwayUnprocessed,
}

impl fmt::Display for TransportFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Dns => f.write_str("DNS resolution failed"),
            Self::Connect => f.write_str("connection establishment failed"),
            Self::Tls => f.write_str("TLS handshake or verification failed"),
            Self::PeerClosed => f.write_str("peer closed connection"),
            Self::Io => f.write_str("transport I/O error"),
            Self::TimedOut => f.write_str("transport operation timed out"),
            Self::Protocol(err) => write!(f, "protocol error: {err}"),
            Self::GoAwayUnprocessed => f.write_str("peer GOAWAY rejected stream unprocessed"),
        }
    }
}

impl Error for TransportFailure {}

/// Factual wire signal or transport failure passed to [`RetryPolicy::decide`].
#[derive(Debug)]
pub enum RetryTrigger<'a> {
    /// Server answered with an HTTP status (for example `429`, `503`, `401`, `403`, `408`, `502`,
    /// `504`).
    Response {
        status: u16,
        retry_after: Option<RetryAfter>,
        headers: &'a HeaderList,
    },
    /// Transport or protocol failure before a final response head was accepted.
    Transport {
        stage: RetryCallStage,
        /// `true` when guaranteed unprocessed by the peer: DNS/connect failure, HTTP/2
        /// `REFUSED_STREAM` or `GOAWAY` with `stream_id > last_peer_stream_id`, or HTTP/3
        /// `H3_REQUEST_REJECTED` or `GOAWAY` with `stream_id >= first_unaccepted_bidi_stream_id`.
        guaranteed_unprocessed: bool,
        error: &'a TransportFailure,
    },
}

/// Complete factual context handed to [`RetryPolicy::decide`].
#[derive(Debug)]
pub struct RetryContext<'a> {
    /// 1-based attempt number (`1` for the initial attempt).
    pub attempt: u32,
    /// Elapsed time since the call started.
    pub elapsed: Duration,
    /// Remaining call deadline budget, if a deadline is configured.
    pub remaining_deadline: Option<Duration>,
    /// HTTP method of the request.
    pub method: &'a Method,
    /// `true` for RFC 9110 section 9.2.2 idempotent methods (`GET`, `HEAD`, `PUT`, `DELETE`,
    /// `OPTIONS`, `TRACE`).
    pub is_idempotent_method: bool,
    /// `true` when the request body can be replayed cleanly (`false` for active unbuffered
    /// streaming request bodies whose chunks already streamed out).
    pub body_replayable: bool,
    /// `true` when at least one request byte has been committed to the wire.
    pub bytes_committed_to_wire: bool,
    /// Factual trigger that prompted retry evaluation.
    pub trigger: RetryTrigger<'a>,
}

/// Decision returned by a caller-supplied [`RetryPolicy`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RetryDecision {
    /// Do not retry; deliver this response or error to the caller now.
    DoNotRetry,
    /// Discard/drain the refused attempt, wait `delay` (`Duration::ZERO` retries immediately),
    /// optionally replace matching headers (for example refreshing an expired `Authorization`
    /// token), and dispatch the next attempt.
    Retry {
        delay: Duration,
        header_updates: Option<HeaderList>,
    },
}

/// Caller-supplied retry policy hook evaluated by [`evaluate_retry`].
pub trait RetryPolicy: Send + Sync + 'static {
    /// Whether this policy may request a nonzero retry delay.
    /// A policy returning `false` may retry immediately. Returning a delay fails the call.
    fn may_delay_retry(&self) -> bool {
        true
    }

    /// Decides whether to retry the call given factual wire and timing context `ctx`.
    fn decide(&self, ctx: &RetryContext<'_>) -> RetryDecision;
}

/// Default [`RetryPolicy`] that never retries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoRetryPolicy;

impl RetryPolicy for NoRetryPolicy {
    fn may_delay_retry(&self) -> bool {
        false
    }

    #[inline]
    fn decide(&self, _ctx: &RetryContext<'_>) -> RetryDecision {
        RetryDecision::DoNotRetry
    }
}

/// Structurally guarded action produced by [`evaluate_retry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetryAction {
    /// Policy declined to retry; deliver the current response or error to the caller.
    DoNotRetry,
    /// Policy requested a retry and all structural guards passed; wait `delay` and dispatch the
    /// updated request head.
    Retry { delay: Duration },
    /// Structural refusal: policy returned [`RetryDecision::Retry`] while
    /// `ctx.body_replayable == false`. Request headers were left untouched.
    RefusedNotReplayable,
    /// Structural refusal: policy returned a `delay >= rem` for `ctx.remaining_deadline == Some(rem)`.
    /// Request headers were left untouched.
    DeadlineExceeded,
}

/// Returns `true` when `method` is idempotent per RFC 9110 section 9.2.2 (`GET`, `HEAD`, `PUT`,
/// `DELETE`, `OPTIONS`, `TRACE`).
#[inline]
pub fn is_idempotent_method(method: &Method) -> bool {
    matches!(
        method.as_str(),
        "GET" | "HEAD" | "PUT" | "DELETE" | "OPTIONS" | "TRACE"
    )
}

/// Extracts and parses the first valid RFC 9110 `Retry-After` header in `headers`, if present.
#[inline]
pub fn parse_retry_after_header(headers: &HeaderList) -> Option<RetryAfter> {
    let raw = headers.get_known(KnownHeader::RetryAfter)?;
    parse_retry_after(raw.as_bytes()).ok()
}

/// Replaces headers on `headers` using `updates` without duplicating header names.
///
/// Removes **all** prior fields matching any `HeaderName` present in `updates` before appending
/// every field from `updates` in order. Multiple fields with the same name inside `updates` itself
/// are all preserved.
pub fn replace_headers(headers: &mut HeaderList, updates: HeaderList) {
    for field in updates.iter() {
        headers.remove_all(&field.name);
    }
    for field in updates.iter() {
        headers.push_field(field.clone());
    }
}

/// Evaluates `policy.decide(ctx)` behind structural non-replayable and deadline guards, updating
/// `request.headers` in place only when a retry is approved.
///
/// Guarantees:
/// - If `policy.decide(ctx)` returns [`RetryDecision::DoNotRetry`], `request` is untouched and
///   [`RetryAction::DoNotRetry`] is returned.
/// - If `!ctx.body_replayable`, any [`RetryDecision::Retry`] is structurally refused with
///   [`RetryAction::RefusedNotReplayable`] and `request` is untouched.
/// - If `ctx.remaining_deadline` is `Some(rem)` and `delay >= rem`, the retry is structurally
///   refused with [`RetryAction::DeadlineExceeded`] and `request` is untouched.
/// - Otherwise, if `header_updates` is `Some(updates)`, [`replace_headers`] removes all prior
///   occurrences of every updated `HeaderName` before inserting `updates`, and
///   [`RetryAction::Retry`] is returned.
pub fn evaluate_retry<P: RetryPolicy + ?Sized>(
    policy: &P,
    ctx: &RetryContext<'_>,
    request: &mut RequestHead,
) -> RetryAction {
    let decision = policy.decide(ctx);
    let RetryDecision::Retry {
        delay,
        header_updates,
    } = decision
    else {
        return RetryAction::DoNotRetry;
    };

    if !ctx.body_replayable {
        return RetryAction::RefusedNotReplayable;
    }

    if let Some(remaining) = ctx.remaining_deadline
        && delay >= remaining
    {
        return RetryAction::DeadlineExceeded;
    }

    if let Some(updates) = header_updates {
        replace_headers(&mut request.headers, updates);
    }

    RetryAction::Retry { delay }
}

/// Decides whether an HTTP/1.1 connection should drain the unread response body after a retryable
/// error response in order to return the socket cleanly to the pool.
///
/// Returns `true` if and only if the remaining body length is known (`Some(n)`) and
/// `n <= max_retry_drain_bytes`. Unknown-length (chunked / read-to-close) or larger error bodies
/// return `false` so the caller closes the socket immediately instead of stalling.
#[inline]
pub const fn should_drain_h1_for_retry(
    remaining_body_bytes: Option<u64>,
    max_retry_drain_bytes: u64,
) -> bool {
    match remaining_body_bytes {
        Some(n) => n <= max_retry_drain_bytes,
        None => false,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/client/retry.rs"]
mod tests;
