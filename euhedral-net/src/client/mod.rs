//! Streaming multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice client ([`EuhedralHttpClient`])
//! and its sans-IO client state machines ([`pool`], [`redirect`], [`retry`], [`range`]).
//!
//! All configuration caps, timeouts, TLS trust anchors, redirect rules, and retry policies are
//! explicitly supplied by the caller (`ES-5`, `ES-11`): this crate ships zero hardcoded retry
//! schedules and zero implicit TLS root certificates.

use std::error::Error;
use std::fmt;
use std::io;
use std::net::SocketAddr;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource};
use euhedral_data_structures::atomics::CachePadded;

use crate::dns::{DnsConfigError, DnsError, DnsResolver, DnsResolverConfig};
use crate::error::ProtocolError;
use crate::frame::{StreamSourceHandle, StreamToken};
use crate::message::{ByteRange, HeaderList, ResponseHead, Scheme};
use crate::piece::PieceChain;
use crate::proto::h1::{H1ConnError, H1Limits, H1LimitsError, H1ParseError};
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Config, H2ConfigError};
#[cfg(feature = "http3")]
use crate::proto::h3::{H3Config, H3ConfigError};
#[cfg(feature = "http3")]
use crate::tls::QuicClientConfig;
#[cfg(feature = "tls")]
use crate::tls::{TlsClientConfig, TlsError};

#[cfg(any(target_os = "linux", target_os = "android", windows))]
mod call;
pub mod pool;
pub mod range;
pub mod redirect;
pub mod retry;

#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub use call::EuhedralHttpClient;
pub use pool::{
    AlpnPreference, CleanH1Conn, ConnectPermit, ConnectionPool, DirtyH1Close, DirtyH1Reason,
    H1AcquireOutcome, H1ActiveConn, MuxAcquireOutcome, MuxConnId, MuxProtocol, MuxStreamLease,
    PoolConfig, PoolConfigError, PoolKey, PoolKeyError, TlsProfileId, WaiterId, WaiterRefused,
};
pub use range::{
    BodyAccounting, BodyAccountingError, BodyProgress, RangeFallbackPolicy, RangeOutcome,
    RangeValidationError, TrailingDisposition, validate_range_response,
};
pub use redirect::{
    CredentialStripRule, RedirectConfig, RedirectConfigError, RedirectError, RedirectOutcome,
    RedirectSanitizer, ResolvedUri, resolve_location,
};
pub use retry::{
    DEFAULT_MAX_RETRY_DRAIN_BYTES, NoRetryPolicy, RetryAction, RetryCallStage, RetryContext,
    RetryDecision, RetryPolicy, RetryTrigger, TransportFailure, evaluate_retry,
    is_idempotent_method, parse_retry_after_header, replace_headers, should_drain_h1_for_retry,
};

/// Default per-`recv` buffer size in bytes for client TCP sockets (`16 KiB`).
pub const DEFAULT_CLIENT_READ_CHUNK: usize = 16 * 1024;

/// Default maximum outbound commands drained per active client stream per turn.
pub const DEFAULT_CLIENT_OUTBOUND_DRAIN_BATCH: usize = 32;

/// Default bounded capacity of a streaming client request's `OutboundCmd` queue.
pub const DEFAULT_CLIENT_MAX_OUTBOUND_CMDS: usize = 1024;

/// Default maximum pending outbound request body bytes queued on a `ClientStreamHandle` (`1 MiB`).
pub const DEFAULT_CLIENT_MAX_PENDING_SEND_BYTES: usize = 1024 * 1024;

/// Default maximum informational `1xx` interim responses accepted before failing a call.
pub const DEFAULT_CLIENT_MAX_INTERIM_RESPONSES: usize = 4;

/// Default bounded frame queue capacity of a [`ClientResponseSource`].
pub const DEFAULT_CLIENT_SOURCE_QUEUE_CAPACITY: usize = 64;

/// Lifecycle stage of a client call where a transport, protocol, or timeout failure occurred.
pub type CallStage = RetryCallStage;

/// Errors surfaced to [`ClientResponseHandler::on_error`] or [`ClientResponseEvent::Error`].
#[derive(Debug)]
pub enum NetError {
    /// Request head, authority, target, or protocol preference was invalid for this client.
    InvalidRequest(String),
    /// Non-blocking DNS resolution failed.
    Dns(DnsError),
    /// Establishing the TCP or QUIC transport connection failed.
    Connect(io::Error),
    /// Socket I/O operation failed at `stage`.
    Io { stage: CallStage, error: io::Error },
    /// Peer closed the connection before response framing completed at `stage`.
    PeerClosed(CallStage),
    /// HTTP/2 or HTTP/3 protocol error or stream reset at `stage`.
    Protocol {
        stage: CallStage,
        error: ProtocolError,
    },
    /// HTTP/1.1 response parser refused malformed or over-limit wire input.
    H1Parse(H1ParseError),
    /// HTTP/1.1 request encoder refused the request head or trailers.
    H1Encode(H1ConnError),
    /// TLS handshake, certificate verification, alert, or kTLS cutover failed.
    #[cfg(feature = "tls")]
    Tls(TlsError),
    /// HTTPS or HTTP/3 was requested without a matching TLS/QUIC client configuration or feature.
    TlsUnavailable(&'static str),
    /// Read-to-close response over TLS ended at TCP EOF without a cryptographic `close_notify`.
    TlsTruncated,
    /// More than `max_interim_responses` informational `1xx` responses arrived on one call.
    TooManyInterimResponses { max: usize },
    /// Peer sent an unsupported interim status (such as unsolicited `101 Switching Protocols`).
    UnexpectedInterim(u16),
    /// Automatic redirect resolution or sanitization failed or was refused by policy.
    Redirect(RedirectError),
    /// `Range` / `Content-Range` response validation failed or `200 OK` was aborted by policy.
    Range(RangeValidationError),
    /// Fixed-length response body was truncated or overran its declared length.
    BodyAccounting(BodyAccountingError),
    /// Caller retry policy requested a retry on a non-replayable streaming request body.
    RetryNotReplayable,
    /// Overall call deadline expired at `stage`.
    DeadlineExceeded(CallStage),
    /// Stage-specific connect, TLS handshake, read, or write timeout expired.
    TimedOut(CallStage),
    /// Call was canceled by `CancelHandle`, `ClientStreamHandle`, or handler failure.
    Canceled,
    /// Connection pool limits and pending waiter budget were exhausted.
    PoolExhausted,
    /// Client was stopped before the call finished.
    ClientStopped,
}

impl fmt::Display for NetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRequest(msg) => write!(f, "invalid client request: {msg}"),
            Self::Dns(err) => write!(f, "DNS lookup failed: {err}"),
            Self::Connect(err) => write!(f, "connect failed: {err}"),
            Self::Io { stage, error } => write!(f, "I/O error during {stage:?}: {error}"),
            Self::PeerClosed(stage) => write!(f, "peer closed connection during {stage:?}"),
            Self::Protocol { stage, error } => {
                write!(f, "protocol error during {stage:?}: {error}")
            }
            Self::H1Parse(err) => write!(f, "HTTP/1.1 parse error: {err}"),
            Self::H1Encode(err) => write!(f, "HTTP/1.1 encode error: {err}"),
            #[cfg(feature = "tls")]
            Self::Tls(err) => write!(f, "TLS error: {err}"),
            Self::TlsUnavailable(msg) => write!(f, "TLS/QUIC unavailable: {msg}"),
            Self::TlsTruncated => {
                f.write_str("TLS stream ended without cryptographic close_notify alert")
            }
            Self::TooManyInterimResponses { max } => {
                write!(f, "exceeded maximum {max} interim 1xx responses")
            }
            Self::UnexpectedInterim(status) => {
                write!(f, "unexpected interim response status {status}")
            }
            Self::Redirect(err) => write!(f, "redirect failed: {err}"),
            Self::Range(err) => write!(f, "range validation failed: {err}"),
            Self::BodyAccounting(err) => write!(f, "response body framing error: {err}"),
            Self::RetryNotReplayable => {
                f.write_str("retry refused because streaming request body is not replayable")
            }
            Self::DeadlineExceeded(stage) => {
                write!(f, "call deadline exceeded during {stage:?}")
            }
            Self::TimedOut(stage) => write!(f, "operation timed out during {stage:?}"),
            Self::Canceled => f.write_str("client call canceled"),
            Self::PoolExhausted => f.write_str("connection pool and waiter capacity exhausted"),
            Self::ClientStopped => f.write_str("HTTP client was stopped"),
        }
    }
}

impl Error for NetError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Dns(err) => Some(err),
            Self::Connect(err) | Self::Io { error: err, .. } => Some(err),
            Self::Protocol { error, .. } => Some(error),
            Self::H1Parse(err) => Some(err),
            Self::H1Encode(err) => Some(err),
            #[cfg(feature = "tls")]
            Self::Tls(err) => Some(err),
            Self::Redirect(err) => Some(err),
            Self::Range(err) => Some(err),
            Self::BodyAccounting(err) => Some(err),
            _ => None,
        }
    }
}

/// Validation failure returned by [`ClientConfig::validate`] or client startup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClientConfigError {
    /// Invalid connection pool configuration.
    InvalidPool(PoolConfigError),
    /// Invalid redirect configuration.
    InvalidRedirect(RedirectConfigError),
    /// Invalid HTTP/1.1 parser limits.
    InvalidH1Limits(H1LimitsError),
    /// Invalid HTTP/2 configuration.
    #[cfg(feature = "http2")]
    InvalidH2Config(H2ConfigError),
    /// Invalid HTTP/3 configuration.
    #[cfg(feature = "http3")]
    InvalidH3Config(H3ConfigError),
    /// Invalid DNS resolver configuration.
    InvalidDns(DnsConfigError),
    /// `read_chunk` was zero.
    ZeroReadChunk,
    /// `outbound_drain_batch` was zero.
    ZeroOutboundDrainBatch,
    /// `max_outbound_cmds` was zero.
    ZeroMaxOutboundCmds,
    /// `max_pending_send_bytes` was zero.
    ZeroMaxPendingSendBytes,
    /// `source_queue_capacity` was zero.
    ZeroSourceQueueCapacity,
    /// A configured timeout (`connect_timeout`, `tls_handshake_timeout`, `read_timeout`, or
    /// `write_timeout`) was `Some(Duration::ZERO)`.
    ZeroTimeout(&'static str),
}

impl fmt::Display for ClientConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPool(err) => write!(f, "invalid PoolConfig: {err}"),
            Self::InvalidRedirect(err) => write!(f, "invalid RedirectConfig: {err}"),
            Self::InvalidH1Limits(err) => write!(f, "invalid H1Limits: {err}"),
            #[cfg(feature = "http2")]
            Self::InvalidH2Config(err) => write!(f, "invalid H2Config: {err}"),
            #[cfg(feature = "http3")]
            Self::InvalidH3Config(err) => write!(f, "invalid H3Config: {err}"),
            Self::InvalidDns(err) => write!(f, "invalid DnsResolverConfig: {err}"),
            Self::ZeroReadChunk => f.write_str("ClientConfig.read_chunk must be >= 1, got 0"),
            Self::ZeroOutboundDrainBatch => {
                f.write_str("ClientConfig.outbound_drain_batch must be >= 1, got 0")
            }
            Self::ZeroMaxOutboundCmds => {
                f.write_str("ClientConfig.max_outbound_cmds must be >= 1, got 0")
            }
            Self::ZeroMaxPendingSendBytes => {
                f.write_str("ClientConfig.max_pending_send_bytes must be >= 1, got 0")
            }
            Self::ZeroSourceQueueCapacity => {
                f.write_str("ClientConfig.source_queue_capacity must be >= 1, got 0")
            }
            Self::ZeroTimeout(field) => {
                write!(f, "ClientConfig.{field} must be non-zero when set, got 0s")
            }
        }
    }
}

impl Error for ClientConfigError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidPool(err) => Some(err),
            Self::InvalidRedirect(err) => Some(err),
            Self::InvalidH1Limits(err) => Some(err),
            #[cfg(feature = "http2")]
            Self::InvalidH2Config(err) => Some(err),
            #[cfg(feature = "http3")]
            Self::InvalidH3Config(err) => Some(err),
            Self::InvalidDns(err) => Some(err),
            _ => None,
        }
    }
}

/// Caller-supplied configuration for [`EuhedralHttpClient<P>`].
///
/// Parameterized over `P: RetryPolicy` (defaulting to [`NoRetryPolicy`]) so retry policy
/// evaluation monomorphizes with zero dynamic dispatch and zero hardcoded retry schedules.
#[derive(Clone)]
pub struct ClientConfig<P: RetryPolicy = NoRetryPolicy> {
    /// Keep-alive and multiplexed connection pool bounds and expirations.
    pub pool: PoolConfig,
    /// Redirect hop cap, downgrade guard, and credential stripping rules.
    pub redirect: RedirectConfig,
    /// Caller-supplied retry policy hook (default [`NoRetryPolicy`]).
    pub retry_policy: P,
    /// HTTP/1.1 response parser limits and trailer policy.
    pub h1: H1Limits,
    /// HTTP/2 client settings and flow-control bounds.
    #[cfg(feature = "http2")]
    pub h2: H2Config,
    /// HTTP/3 client settings and QPACK bounds.
    #[cfg(feature = "http3")]
    pub h3: H3Config,
    /// Optional TCP TLS 1.2/1.3 client configuration (explicit caller trust anchors only).
    #[cfg(feature = "tls")]
    pub tls: Option<Arc<TlsClientConfig>>,
    /// Optional QUIC/HTTP/3 TLS 1.3 client configuration (`TlsClientConfig::new_quic`).
    #[cfg(feature = "http3")]
    pub quic_tls: Option<Arc<QuicClientConfig>>,
    /// Optional external [`DnsResolver`] implementation (client borrows it without stopping it).
    pub dns_resolver: Option<Arc<dyn DnsResolver>>,
    /// Optional [`DnsResolverConfig`] used to start a client-owned `AsyncDnsResolver` (stopped
    /// cleanly on client shutdown) when `dns_resolver` is `None`.
    pub dns_config: Option<DnsResolverConfig>,
    /// Default ALPN/protocol preference when [`CallOptions::alpn_preference`] is `None`.
    pub default_alpn: AlpnPreference,
    /// TCP/QUIC connection establishment timeout (`None` disables).
    pub connect_timeout: Option<Duration>,
    /// TLS handshake timeout (`None` disables).
    pub tls_handshake_timeout: Option<Duration>,
    /// Per-read socket timeout (`None` disables).
    pub read_timeout: Option<Duration>,
    /// Per-write socket timeout (`None` disables).
    pub write_timeout: Option<Duration>,
    /// Receive buffer size in bytes per TCP `recv_frame_with` / `recv_tls_frame_with`.
    pub read_chunk: usize,
    /// Maximum outbound stream commands drained per stream turn.
    pub outbound_drain_batch: usize,
    /// Bounded command queue capacity for each `ClientStreamHandle`.
    pub max_outbound_cmds: usize,
    /// Maximum queued outbound body bytes per `ClientStreamHandle`.
    pub max_pending_send_bytes: usize,
    /// Maximum informational `1xx` responses accepted on a single call.
    pub max_interim_responses: usize,
    /// Bounded frame queue capacity for each [`ClientResponseSource`].
    pub source_queue_capacity: usize,
    /// Enable `TCP_NODELAY` on outbound TCP sockets (default `true`).
    pub tcp_nodelay: bool,
    /// Optional local IPv4 bind address for the client QUIC UDP socket (defaults to `0.0.0.0:0`).
    #[cfg(feature = "http3")]
    pub quic_bind_v4: Option<SocketAddr>,
    /// Optional local IPv6 bind address for the client QUIC UDP socket (defaults to `[::]:0`).
    #[cfg(feature = "http3")]
    pub quic_bind_v6: Option<SocketAddr>,
}

impl Default for ClientConfig<NoRetryPolicy> {
    fn default() -> Self {
        Self::with_retry_policy(NoRetryPolicy)
    }
}

impl<P: RetryPolicy> ClientConfig<P> {
    /// Creates a [`ClientConfig`] carrying caller-supplied `retry_policy` and documented defaults.
    pub fn with_retry_policy(retry_policy: P) -> Self {
        Self {
            pool: PoolConfig::default(),
            redirect: RedirectConfig::default(),
            retry_policy,
            h1: H1Limits::default(),
            #[cfg(feature = "http2")]
            h2: H2Config::default(),
            #[cfg(feature = "http3")]
            h3: H3Config::default(),
            #[cfg(feature = "tls")]
            tls: None,
            #[cfg(feature = "http3")]
            quic_tls: None,
            dns_resolver: None,
            dns_config: None,
            default_alpn: AlpnPreference::Http2OrHttp1,
            connect_timeout: Some(Duration::from_secs(10)),
            tls_handshake_timeout: Some(Duration::from_secs(10)),
            read_timeout: Some(Duration::from_secs(30)),
            write_timeout: Some(Duration::from_secs(30)),
            read_chunk: DEFAULT_CLIENT_READ_CHUNK,
            outbound_drain_batch: DEFAULT_CLIENT_OUTBOUND_DRAIN_BATCH,
            max_outbound_cmds: DEFAULT_CLIENT_MAX_OUTBOUND_CMDS,
            max_pending_send_bytes: DEFAULT_CLIENT_MAX_PENDING_SEND_BYTES,
            max_interim_responses: DEFAULT_CLIENT_MAX_INTERIM_RESPONSES,
            source_queue_capacity: DEFAULT_CLIENT_SOURCE_QUEUE_CAPACITY,
            tcp_nodelay: true,
            #[cfg(feature = "http3")]
            quic_bind_v4: None,
            #[cfg(feature = "http3")]
            quic_bind_v6: None,
        }
    }

    /// Validates every configuration cap, limit, timeout, and sub-configuration (`ES-5`, `ES-11`).
    pub fn validate(&self) -> Result<(), ClientConfigError> {
        self.pool
            .validate()
            .map_err(ClientConfigError::InvalidPool)?;
        self.redirect
            .validate()
            .map_err(ClientConfigError::InvalidRedirect)?;
        self.h1
            .validate()
            .map_err(ClientConfigError::InvalidH1Limits)?;
        #[cfg(feature = "http2")]
        self.h2
            .validate()
            .map_err(ClientConfigError::InvalidH2Config)?;
        #[cfg(feature = "http3")]
        self.h3
            .validate()
            .map_err(ClientConfigError::InvalidH3Config)?;
        if let Some(dns_cfg) = &self.dns_config {
            dns_cfg.validate().map_err(ClientConfigError::InvalidDns)?;
        }
        if self.read_chunk == 0 {
            return Err(ClientConfigError::ZeroReadChunk);
        }
        if self.outbound_drain_batch == 0 {
            return Err(ClientConfigError::ZeroOutboundDrainBatch);
        }
        if self.max_outbound_cmds == 0 {
            return Err(ClientConfigError::ZeroMaxOutboundCmds);
        }
        if self.max_pending_send_bytes == 0 {
            return Err(ClientConfigError::ZeroMaxPendingSendBytes);
        }
        if self.source_queue_capacity == 0 {
            return Err(ClientConfigError::ZeroSourceQueueCapacity);
        }
        if self.connect_timeout == Some(Duration::ZERO) {
            return Err(ClientConfigError::ZeroTimeout("connect_timeout"));
        }
        if self.tls_handshake_timeout == Some(Duration::ZERO) {
            return Err(ClientConfigError::ZeroTimeout("tls_handshake_timeout"));
        }
        if self.read_timeout == Some(Duration::ZERO) {
            return Err(ClientConfigError::ZeroTimeout("read_timeout"));
        }
        if self.write_timeout == Some(Duration::ZERO) {
            return Err(ClientConfigError::ZeroTimeout("write_timeout"));
        }
        Ok(())
    }
}

impl<P: RetryPolicy> fmt::Debug for ClientConfig<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = f.debug_struct("ClientConfig");
        s.field("pool", &self.pool)
            .field("redirect", &self.redirect)
            .field("default_alpn", &self.default_alpn)
            .field("connect_timeout", &self.connect_timeout)
            .field("tls_handshake_timeout", &self.tls_handshake_timeout)
            .field("read_timeout", &self.read_timeout)
            .field("write_timeout", &self.write_timeout)
            .field("read_chunk", &self.read_chunk)
            .field("outbound_drain_batch", &self.outbound_drain_batch)
            .field("max_outbound_cmds", &self.max_outbound_cmds)
            .field("max_pending_send_bytes", &self.max_pending_send_bytes)
            .field("max_interim_responses", &self.max_interim_responses)
            .field("source_queue_capacity", &self.source_queue_capacity)
            .field("tcp_nodelay", &self.tcp_nodelay)
            .field("has_dns_resolver", &self.dns_resolver.is_some())
            .field("has_dns_config", &self.dns_config.is_some());
        #[cfg(feature = "tls")]
        s.field("has_tls", &self.tls.is_some());
        #[cfg(feature = "http3")]
        s.field("has_quic_tls", &self.quic_tls.is_some());
        s.finish_non_exhaustive()
    }
}

/// Per-call options overriding [`ClientConfig`] defaults for one HTTP request or stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallOptions {
    /// Overall deadline for the entire call (including DNS, connect, redirects, and retries).
    pub deadline: Option<Duration>,
    /// Explicit remote socket address bypassing DNS lookup while preserving `RequestHead`
    /// `Host` / `:authority` and TLS SNI.
    pub explicit_addr: Option<SocketAddr>,
    /// Optional explicit scheme override (`Http` or `Https`).
    pub scheme: Option<Scheme>,
    /// Optional ALPN/protocol preference override for this call.
    pub alpn_preference: Option<AlpnPreference>,
    /// Optional `Range` request specification validated against `206`/`200`/`416` responses.
    pub range: Option<ByteRange>,
    /// How to handle a `200 OK` full-body response when `range` is `Some(...)`.
    pub range_fallback: RangeFallbackPolicy,
    /// Optional per-call redirect policy override.
    pub redirect: Option<RedirectConfig>,
    /// Allow HTTP/1.x read-to-close responses (default `true`).
    pub allow_read_to_close: bool,
    /// Allow TLS read-to-close responses to finish on raw TCP EOF without `close_notify` (default
    /// `false`, preventing TLS truncation attacks).
    pub allow_unauthenticated_eof: bool,
    /// Fail with `NetError::BodyAccounting(FramingOverrun)` if unexpected trailing bytes follow a
    /// fixed-length HTTP/1.1 response (default `false`: deliver exact body and close socket dirty).
    pub strict_framing_overrun: bool,
    /// Maximum unread HTTP/1.1 error body bytes drained to keep a socket pooled on retry.
    pub max_retry_drain_bytes: u64,
    /// TLS profile key isolating pooled connections across distinct TLS contexts.
    pub tls_profile: TlsProfileId,
    /// Optional per-call override for `ClientStreamHandle` bounded command queue capacity.
    pub stream_outbound_cmds: Option<usize>,
    /// Optional per-call override for `ClientStreamHandle` pending outbound byte cap.
    pub stream_max_pending_send_bytes: Option<usize>,
}

impl Default for CallOptions {
    fn default() -> Self {
        Self {
            deadline: None,
            explicit_addr: None,
            scheme: None,
            alpn_preference: None,
            range: None,
            range_fallback: RangeFallbackPolicy::AcceptFullBody,
            redirect: None,
            allow_read_to_close: true,
            allow_unauthenticated_eof: false,
            strict_framing_overrun: false,
            max_retry_drain_bytes: DEFAULT_MAX_RETRY_DRAIN_BYTES,
            tls_profile: TlsProfileId::new(0),
            stream_outbound_cmds: None,
            stream_max_pending_send_bytes: None,
        }
    }
}

impl CallOptions {
    /// Sets an explicit remote socket address bypassing DNS.
    #[inline]
    pub fn with_explicit_addr(mut self, addr: SocketAddr) -> Self {
        self.explicit_addr = Some(addr);
        self
    }

    /// Sets the overall call deadline.
    #[inline]
    pub fn with_deadline(mut self, deadline: Duration) -> Self {
        self.deadline = Some(deadline);
        self
    }

    /// Sets the ALPN/protocol preference for this call.
    #[inline]
    pub fn with_alpn(mut self, alpn: AlpnPreference) -> Self {
        self.alpn_preference = Some(alpn);
        self
    }

    /// Sets the target URI scheme (`Scheme::Http` or `Scheme::Https`).
    #[inline]
    pub fn with_scheme(mut self, scheme: Scheme) -> Self {
        self.scheme = Some(scheme);
        self
    }

    /// Sets a byte range specification and fallback policy for this call.
    #[inline]
    pub fn with_range(mut self, range: ByteRange, fallback: RangeFallbackPolicy) -> Self {
        self.range = Some(range);
        self.range_fallback = fallback;
        self
    }

    /// Sets a per-call redirect configuration override.
    #[inline]
    pub fn with_redirect(mut self, redirect: RedirectConfig) -> Self {
        self.redirect = Some(redirect);
        self
    }
}

/// Callback handler invoked sequentially on lattice workers as response events arrive.
///
/// Response body pieces are delivered incrementally through [`on_pieces`](Self::on_pieces) as wire
/// slices arrive, without buffering the complete body first.
pub trait ClientResponseHandler: Send + 'static {
    /// Invoked when a non-final `1xx` informational head arrives (bounded by `max_interim_responses`).
    fn on_interim_head(&mut self, _head: ResponseHead) {}

    /// Invoked once when the final response status and headers arrive.
    fn on_head(&mut self, head: ResponseHead, header: &mut FrameHeader) -> Result<(), FrameError>;

    /// Invoked incrementally as each batch of response body `Piece`s arrives.
    fn on_pieces(&mut self, pieces: PieceChain, header: &mut FrameHeader)
    -> Result<(), FrameError>;

    /// Invoked once when the response completes cleanly (carrying optional validated trailers).
    fn on_complete(
        &mut self,
        trailers: Option<HeaderList>,
        header: &mut FrameHeader,
    ) -> Result<(), FrameError>;

    /// Invoked once if the call fails, resets, times out, or is canceled.
    fn on_error(&mut self, error: NetError);
}

/// Discrete response event delivered through [`ClientResponseFrame`] and [`ClientResponseSource`].
#[derive(Debug)]
pub enum ClientResponseEvent {
    /// Informational `1xx` interim response head.
    InterimHead(ResponseHead),
    /// Final response head alongside validated [`RangeOutcome`].
    Head {
        head: ResponseHead,
        range_outcome: RangeOutcome,
    },
    /// Next incremental batch of response body pieces.
    Pieces(PieceChain),
    /// Response completed cleanly with optional validated trailers.
    Complete { trailers: Option<HeaderList> },
    /// Call terminated with an error or cancellation.
    Error(NetError),
}

/// Worker [`Frame`] emitted by [`ClientResponseSource`] carrying one [`ClientResponseEvent`].
///
/// Downstream `LatticeReceiver` consumers may either execute this frame normally or inspect/extract
/// the event via [`ClientResponseFrame::take_event`] after downcasting.
#[derive(Debug)]
pub struct ClientResponseFrame {
    event: Option<ClientResponseEvent>,
}

impl ClientResponseFrame {
    /// Wraps `event` in a new [`ClientResponseFrame`].
    #[inline]
    pub const fn new(event: ClientResponseEvent) -> Self {
        Self { event: Some(event) }
    }

    /// Borrows the carried event, if not yet taken.
    #[inline]
    pub fn event(&self) -> Option<&ClientResponseEvent> {
        self.event.as_ref()
    }

    /// Takes ownership of the carried event.
    #[inline]
    pub fn take_event(&mut self) -> Option<ClientResponseEvent> {
        self.event.take()
    }
}

impl Frame for ClientResponseFrame {}

/// Demand-driven [`LatticeSource`] for consuming a `ServerStream` or `Bidi` client response inside
/// a downstream lattice subgraph (`SE-1`).
///
/// Delegates [`LatticeSource`] demand and pull semantics to [`StreamSourceHandle`], emitting
/// response frames only up to downstream `request(demand)` / `pull(...)`.
#[derive(Debug)]
pub struct ClientResponseSource {
    inner: Arc<StreamSourceHandle>,
}

impl ClientResponseSource {
    /// Creates a bounded [`ClientResponseSource`] backed by a [`StreamSourceHandle`].
    pub fn new(token: StreamToken, queue_capacity: NonZeroUsize) -> Arc<Self> {
        Arc::new(Self {
            inner: StreamSourceHandle::new(token, queue_capacity, None, None),
        })
    }

    /// Creates a bounded [`ClientResponseSource`] with a shard wakeup hook invoked whenever
    /// downstream demand or consumption frees queue space.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    pub(crate) fn with_wake(
        token: StreamToken,
        queue_capacity: NonZeroUsize,
        wake: Option<Arc<dyn crate::frame::ShardWake>>,
    ) -> Arc<Self> {
        Arc::new(Self {
            inner: StreamSourceHandle::new(token, queue_capacity, None, wake),
        })
    }

    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub fn token(&self) -> StreamToken {
        self.inner.token()
    }

    /// Returns currently banked downstream frame demand.
    #[inline]
    pub fn banked_demand(&self) -> u64 {
        self.inner.banked_demand()
    }

    /// Returns `true` when the bounded response queue is currently full.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn is_full(&self) -> bool {
        self.inner.is_full()
    }

    /// Enqueues a ready response frame into the bounded source queue.
    #[inline]
    pub(crate) fn enqueue(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.inner.enqueue(frame)
    }

    /// Enqueues the final response frame and marks the producer finished in one step so downstream
    /// completes once this frame drains.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn enqueue_final(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.inner.enqueue_final(frame)
    }
}

impl LatticeSource for ClientResponseSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        Arc::clone(&self.inner).add_downstream(downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.inner.pull(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        self.inner.request(demand);
    }

    fn complete(&self) {
        self.inner.complete();
    }

    fn is_complete(&self) -> bool {
        self.inner.is_complete()
    }
}

/// Lock-free cache-line padded client telemetry counters (`ES-22`).
pub struct ClientCounters {
    calls_started: CachePadded<AtomicU64>,
    calls_completed: CachePadded<AtomicU64>,
    calls_failed: CachePadded<AtomicU64>,
    calls_canceled: CachePadded<AtomicU64>,
    connections_opened: CachePadded<AtomicU64>,
    connections_reused: CachePadded<AtomicU64>,
    redirects_followed: CachePadded<AtomicU64>,
    retries_attempted: CachePadded<AtomicU64>,
    ktls_active: CachePadded<AtomicU64>,
    ktls_fallbacks: CachePadded<AtomicU64>,
}

impl Default for ClientCounters {
    fn default() -> Self {
        Self::new()
    }
}

impl ClientCounters {
    /// Creates zero-initialized client telemetry counters.
    pub fn new() -> Self {
        Self {
            calls_started: CachePadded::new(AtomicU64::new(0)),
            calls_completed: CachePadded::new(AtomicU64::new(0)),
            calls_failed: CachePadded::new(AtomicU64::new(0)),
            calls_canceled: CachePadded::new(AtomicU64::new(0)),
            connections_opened: CachePadded::new(AtomicU64::new(0)),
            connections_reused: CachePadded::new(AtomicU64::new(0)),
            redirects_followed: CachePadded::new(AtomicU64::new(0)),
            retries_attempted: CachePadded::new(AtomicU64::new(0)),
            ktls_active: CachePadded::new(AtomicU64::new(0)),
            ktls_fallbacks: CachePadded::new(AtomicU64::new(0)),
        }
    }

    #[inline]
    pub fn calls_started(&self) -> u64 {
        self.calls_started.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn calls_completed(&self) -> u64 {
        self.calls_completed.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn calls_failed(&self) -> u64 {
        self.calls_failed.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn calls_canceled(&self) -> u64 {
        self.calls_canceled.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn connections_opened(&self) -> u64 {
        self.connections_opened.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn connections_reused(&self) -> u64 {
        self.connections_reused.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn redirects_followed(&self) -> u64 {
        self.redirects_followed.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn retries_attempted(&self) -> u64 {
        self.retries_attempted.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn ktls_active(&self) -> u64 {
        self.ktls_active.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn ktls_fallbacks(&self) -> u64 {
        self.ktls_fallbacks.load(Ordering::Relaxed)
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_calls_started(&self) {
        self.calls_started.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_calls_completed(&self) {
        self.calls_completed.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_calls_failed(&self) {
        self.calls_failed.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_calls_canceled(&self) {
        self.calls_canceled.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_connections_opened(&self) {
        self.connections_opened.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_connections_reused(&self) {
        self.connections_reused.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_redirects_followed(&self) {
        self.redirects_followed.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub(crate) fn inc_retries_attempted(&self) {
        self.retries_attempted.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(all(
        feature = "tls",
        any(target_os = "linux", target_os = "android", windows)
    ))]
    #[inline]
    pub(crate) fn inc_ktls_active(&self) {
        self.ktls_active.fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(all(
        feature = "tls",
        any(target_os = "linux", target_os = "android", windows)
    ))]
    #[inline]
    pub(crate) fn inc_ktls_fallbacks(&self) {
        self.ktls_fallbacks.fetch_add(1, Ordering::Relaxed);
    }
}

impl fmt::Debug for ClientCounters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientCounters")
            .field("calls_started", &self.calls_started())
            .field("calls_completed", &self.calls_completed())
            .field("calls_failed", &self.calls_failed())
            .field("calls_canceled", &self.calls_canceled())
            .field("connections_opened", &self.connections_opened())
            .field("connections_reused", &self.connections_reused())
            .field("redirects_followed", &self.redirects_followed())
            .field("retries_attempted", &self.retries_attempted())
            .field("ktls_active", &self.ktls_active())
            .field("ktls_fallbacks", &self.ktls_fallbacks())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::{ClientConfig, ClientConfigError, NoRetryPolicy};

    #[test]
    fn client_config_validates_zero_caps_and_zero_timeouts() {
        assert!(ClientConfig::default().validate().is_ok());

        let c = ClientConfig {
            read_chunk: 0,
            ..ClientConfig::default()
        };
        assert_eq!(c.validate(), Err(ClientConfigError::ZeroReadChunk));

        let c = ClientConfig {
            outbound_drain_batch: 0,
            ..ClientConfig::default()
        };
        assert_eq!(c.validate(), Err(ClientConfigError::ZeroOutboundDrainBatch));

        let c = ClientConfig {
            max_outbound_cmds: 0,
            ..ClientConfig::default()
        };
        assert_eq!(c.validate(), Err(ClientConfigError::ZeroMaxOutboundCmds));

        let c = ClientConfig {
            max_pending_send_bytes: 0,
            ..ClientConfig::default()
        };
        assert_eq!(
            c.validate(),
            Err(ClientConfigError::ZeroMaxPendingSendBytes)
        );

        let c = ClientConfig {
            source_queue_capacity: 0,
            ..ClientConfig::default()
        };
        assert_eq!(
            c.validate(),
            Err(ClientConfigError::ZeroSourceQueueCapacity)
        );

        for field in [
            "connect_timeout",
            "tls_handshake_timeout",
            "read_timeout",
            "write_timeout",
        ] {
            let mut c = ClientConfig::with_retry_policy(NoRetryPolicy);
            match field {
                "connect_timeout" => c.connect_timeout = Some(Duration::ZERO),
                "tls_handshake_timeout" => c.tls_handshake_timeout = Some(Duration::ZERO),
                "read_timeout" => c.read_timeout = Some(Duration::ZERO),
                "write_timeout" => c.write_timeout = Some(Duration::ZERO),
                _ => unreachable!(),
            }
            assert_eq!(c.validate(), Err(ClientConfigError::ZeroTimeout(field)));
        }
    }
}
