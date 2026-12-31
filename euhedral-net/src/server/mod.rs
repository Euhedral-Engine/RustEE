//! Multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice server (`EuhedralHttpServer`).
//!
//! Runs over `ControlPlaneLattice` and `AsyncIo` with `#![forbid(unsafe_code)]`
//! and zero locks on steady-state request/stream paths:
//! - Accepted TCP sockets attach one per-connection `TcpConnSource<H>` directly to
//!   `ControlPlaneLattice`, supporting plain HTTP/1.1 (with `Sequencer`-ordered pipelining),
//!   `h2c` prior knowledge, userspace TLS, and race-free Linux kTLS (`SOL_TLS`) cutover.
//! - QUIC / HTTP/3 connections run inside `quic::QuicEndpointSource` over `AsyncIo` UDP
//!   sockets with GSO fallback, GRO splitting, and a single endpoint timer multiplexed via
//!   `H3EndpointCore`'s `IndexedHeap<Instant>`.
//! - Shutdown follows a deterministic four-phase [`StopPolicy`] cascade, delivering the
//!   caller's `stopped` frame from `StopBarrier` only after every `AsyncIo` operation has reaped
//!   and every server `LatticeSource` has drained and completed.

use euhedral_data_structures::sync::Callback;
use std::error::Error;
use std::fmt;
use std::io;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};
use std::time::Duration;

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{AbstractExecutor, DownstreamSlot, LatticeReceiver, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::atomics::{CachePadded, ClosableCount};
use euhedral_graph::clock::Clock;
use euhedral_io::{AsyncIo, AsyncIoOptions};

use crate::error::{DefaultErrorReplyFormatter, ErrorReplyFormatter};
use crate::frame::{HttpFrame, HttpService};
use crate::message::HeaderValue;
use crate::proto::h1::{H1Limits, H1LimitsError};
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Config, H2ConfigError};
#[cfg(feature = "http3")]
use crate::proto::h3::{H3Config, H3ConfigError};
use crate::station::ReadyQueue;
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;

mod conn;
mod detach;
mod h1;
#[cfg(feature = "http2")]
mod h2;
mod listener;
mod manual;

#[cfg(feature = "http3")]
use detach::BoundUdp;
use detach::SocketHandoff;
pub use detach::{HttpServerDetach, HttpServerSockets};
pub use manual::ManualHttpServer;
use manual::ServerDriver;
#[cfg(feature = "http3")]
mod quic;
#[cfg(test)]
#[path = "../../tests/unit/server_support.rs"]
mod test_support;
mod tls_io;

use conn::{ConnControl, TcpConnSource};
use listener::TcpListenerSource;
#[cfg(feature = "http3")]
use quic::{QuicControl, QuicEndpointSource};

/// Default number of outbound commands drained per connection on each pump turn.
pub const DEFAULT_OUTBOUND_DRAIN_BATCH: usize = 32;

/// Default read chunk size in bytes for TCP `recv_frame_with` / `recv_tls_frame_with`.
pub const DEFAULT_READ_CHUNK: usize = 16 * 1024;

/// Default per-stream cap in bytes on unsent outbound response body data on
/// [`ServerStreamSender`](crate::ServerStreamSender).
pub const DEFAULT_MAX_STREAM_TX_BYTES: usize = 1024 * 1024;

/// Default maximum number of HTTP/1.1 pipelined unary requests dispatched in parallel per
/// connection before pausing further request parsing until responses complete.
pub const DEFAULT_MAX_H1_PIPELINED_REQUESTS: usize = 16;

/// Deterministic four-phase graceful shutdown policy for [`EuhedralHttpServer`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StopPolicy {
    /// Maximum duration active requests and streams may continue after `stop` before forced
    /// escalation. `None` waits indefinitely; `Some(Duration::ZERO)` escalates immediately.
    pub drain_limit: Option<Duration>,
    /// Grace interval between initial max-ID `GOAWAY` and final boundary `GOAWAY` on HTTP/2 and
    /// HTTP/3 so in-flight client requests are not raced.
    pub goaway_rtt_grace: Duration,
    /// Socket close-linger cap while stopping (bounds half-close read discard on HTTP/1.1).
    pub stop_linger_limit: Duration,
    /// Whether `stop` sets `draining` and fires `on_drain` on active streams.
    pub signal_active_streams: bool,
}

impl Default for StopPolicy {
    fn default() -> Self {
        Self {
            drain_limit: Some(Duration::from_secs(30)),
            goaway_rtt_grace: Duration::from_millis(250),
            stop_linger_limit: Duration::from_secs(1),
            signal_active_streams: true,
        }
    }
}

impl StopPolicy {
    /// Immediate forced shutdown policy (`drain_limit = Some(Duration::ZERO)`).
    #[inline]
    pub const fn immediate() -> Self {
        Self {
            drain_limit: Some(Duration::ZERO),
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        }
    }
}

/// Configuration validation errors returned at [`HttpServerConfig::validate`] or
/// [`EuhedralHttpServer::serve`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HttpServerConfigError {
    /// Neither `tcp_bind` nor `udp_bind` was provided.
    NoBindAddress,
    /// `tcp_bind` was set while also supplying a pre-bound `TcpListener` to
    /// [`EuhedralHttpServer::serve_with_listener`].
    ConflictingTcpBind,
    /// `max_connections` was zero.
    ZeroMaxConnections,
    /// `read_chunk` was zero.
    ZeroReadChunk,
    /// `outbound_drain_batch` was zero.
    ZeroOutboundDrainBatch,
    /// `max_stream_tx_bytes` was set to `Some(0)`.
    ZeroMaxStreamTxBytes,
    /// `max_h1_pipelined_requests` was zero.
    ZeroMaxH1PipelinedRequests,
    /// `accept_backoff` was zero.
    ZeroAcceptBackoff,
    /// `accept_backoff` exceeds the startup clock's instant range.
    AcceptBackoffOutOfRange,
    /// Invalid HTTP/1.1 parser limits.
    InvalidH1Limits(H1LimitsError),
    /// Invalid HTTP/2 settings.
    #[cfg(feature = "http2")]
    InvalidH2Config(H2ConfigError),
    /// Invalid HTTP/3 settings.
    #[cfg(feature = "http3")]
    InvalidH3Config(H3ConfigError),
    /// `udp_bind` was configured without `quic_tls` (or a TLS 1.3 `tls` config).
    #[cfg(feature = "http3")]
    MissingQuicTlsConfig,
    /// Provided QUIC TLS configuration could not produce a TLS 1.3 QUIC server crypto config.
    #[cfg(feature = "http3")]
    InvalidQuicTlsConfig(String),
    /// `udp_bind` was configured while the `http3` crate feature is disabled.
    UdpBindRequiresHttp3Feature,
}

impl fmt::Display for HttpServerConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoBindAddress => {
                f.write_str("at least one of tcp_bind or udp_bind must be configured")
            }
            Self::ConflictingTcpBind => {
                f.write_str("tcp_bind must be None when supplying a pre-bound TcpListener")
            }
            Self::ZeroMaxConnections => f.write_str("max_connections must be at least 1, got 0"),
            Self::ZeroReadChunk => f.write_str("read_chunk must be at least 1, got 0"),
            Self::ZeroOutboundDrainBatch => {
                f.write_str("outbound_drain_batch must be at least 1, got 0")
            }
            Self::ZeroMaxStreamTxBytes => {
                f.write_str("max_stream_tx_bytes must be at least 1 when set, got 0")
            }
            Self::ZeroMaxH1PipelinedRequests => {
                f.write_str("max_h1_pipelined_requests must be at least 1, got 0")
            }
            Self::AcceptBackoffOutOfRange => f.write_str("accept_backoff exceeds the clock range"),
            Self::ZeroAcceptBackoff => f.write_str("accept_backoff must be greater than zero"),
            Self::InvalidH1Limits(err) => write!(f, "invalid H1Limits: {err}"),
            #[cfg(feature = "http2")]
            Self::InvalidH2Config(err) => write!(f, "invalid H2Config: {err}"),
            #[cfg(feature = "http3")]
            Self::InvalidH3Config(err) => write!(f, "invalid H3Config: {err}"),
            #[cfg(feature = "http3")]
            Self::MissingQuicTlsConfig => {
                f.write_str("udp_bind requires quic_tls or a TLS 1.3 tls configuration")
            }
            #[cfg(feature = "http3")]
            Self::InvalidQuicTlsConfig(msg) => write!(f, "invalid QUIC TLS config: {msg}"),
            Self::UdpBindRequiresHttp3Feature => {
                f.write_str("udp_bind requires enabling the `http3` crate feature")
            }
        }
    }
}

impl Error for HttpServerConfigError {}

/// Caller-supplied configuration for [`EuhedralHttpServer`].
///
/// Every bind address, connection cap, protocol limit, TLS configuration, error reply formatter,
/// and stop policy is explicitly supplied and validated at startup (`ES-5`, `ES-11`).
#[derive(Clone)]
pub struct HttpServerConfig {
    /// Optional TCP bind address for HTTP/1.1 and HTTP/2 (`h2` over TLS or `h2c`).
    pub tcp_bind: Option<SocketAddr>,
    /// Optional UDP bind address for QUIC / HTTP/3 (`feature = "http3"`).
    pub udp_bind: Option<SocketAddr>,
    /// Maximum concurrent TCP connections across the server.
    pub max_connections: usize,
    /// Per-`recv` buffer size in bytes.
    pub read_chunk: usize,
    /// Maximum `OutboundCmd` items drained per connection per pump turn.
    pub outbound_drain_batch: usize,
    /// Per-stream cap in bytes on unsent outbound response body data. `None` sets no bound at
    /// all: nothing but the peer's flow control limits what a stream may queue.
    pub max_stream_tx_bytes: Option<usize>,
    /// Maximum HTTP/1.1 pipelined unary requests in flight per connection (must be at least 1).
    pub max_h1_pipelined_requests: usize,
    /// Set `TCP_NODELAY` on accepted TCP sockets (default `true`).
    pub tcp_nodelay: bool,
    /// Back-off duration after a transient `accept` error.
    pub accept_backoff: Duration,
    /// HTTP/1.1 request header read timeout (`None` disables).
    pub header_read_limit: Option<Duration>,
    /// HTTP/1.1 idle keep-alive timeout (`None` disables).
    pub idle_limit: Option<Duration>,
    /// HTTP/1.1 request body read timeout (`None` disables).
    pub body_read_limit: Option<Duration>,
    /// Per-write socket send timeout (`None` disables).
    pub write_limit: Option<Duration>,
    /// Normal half-close linger cap when closing an HTTP/1.1 connection after an error reply.
    pub linger_limit: Duration,
    /// HTTP/1.1 parser limits and trailer policy.
    pub h1: H1Limits,
    /// HTTP/2 protocol configuration and flood limits.
    #[cfg(feature = "http2")]
    pub h2: H2Config,
    /// HTTP/3 protocol configuration.
    #[cfg(feature = "http3")]
    pub h3: H3Config,
    /// Optional TCP TLS 1.2/1.3 configuration (supporting ALPN `h2` / `http/1.1` and Linux kTLS).
    #[cfg(feature = "tls")]
    pub tls: Option<Arc<TlsServerConfig>>,
    /// Optional dedicated QUIC/HTTP/3 TLS 1.3 configuration (falls back to `tls` if `None`).
    #[cfg(feature = "http3")]
    pub quic_tls: Option<Arc<TlsServerConfig>>,
    /// Optional `Alt-Svc` header value injected onto HTTP/1.1 and HTTP/2 responses.
    pub alt_svc: Option<HeaderValue>,
    /// Default graceful stop policy used by [`HttpServerHandle::stop`].
    pub stop_policy: StopPolicy,
    /// Formatter invoked under `catch_unwind` for server-generated `4xx`/`5xx` replies.
    pub error_formatter: Arc<dyn ErrorReplyFormatter>,
}

impl Default for HttpServerConfig {
    fn default() -> Self {
        Self {
            tcp_bind: None,
            udp_bind: None,
            max_connections: 1024,
            read_chunk: DEFAULT_READ_CHUNK,
            outbound_drain_batch: DEFAULT_OUTBOUND_DRAIN_BATCH,
            max_stream_tx_bytes: Some(DEFAULT_MAX_STREAM_TX_BYTES),
            max_h1_pipelined_requests: DEFAULT_MAX_H1_PIPELINED_REQUESTS,
            tcp_nodelay: true,
            accept_backoff: Duration::from_millis(100),
            header_read_limit: Some(Duration::from_secs(30)),
            idle_limit: Some(Duration::from_secs(60)),
            body_read_limit: Some(Duration::from_secs(30)),
            write_limit: Some(Duration::from_secs(30)),
            linger_limit: Duration::from_secs(5),
            h1: H1Limits::default(),
            #[cfg(feature = "http2")]
            h2: H2Config::default(),
            #[cfg(feature = "http3")]
            h3: H3Config::default(),
            #[cfg(feature = "tls")]
            tls: None,
            #[cfg(feature = "http3")]
            quic_tls: None,
            alt_svc: None,
            stop_policy: StopPolicy::default(),
            error_formatter: Arc::new(DefaultErrorReplyFormatter),
        }
    }
}

impl HttpServerConfig {
    /// Validates every configuration bound at entry (`ES-5`, `ES-11`).
    pub fn validate(&self) -> Result<(), HttpServerConfigError> {
        self.validate_with_sockets(false, false)
    }

    pub(crate) fn validate_with_sockets(
        &self,
        has_tcp_listener: bool,
        has_udp_socket: bool,
    ) -> Result<(), HttpServerConfigError> {
        if has_tcp_listener {
            if self.tcp_bind.is_some() {
                return Err(HttpServerConfigError::ConflictingTcpBind);
            }
        } else if self.tcp_bind.is_none() && self.udp_bind.is_none() && !has_udp_socket {
            return Err(HttpServerConfigError::NoBindAddress);
        }
        if self.max_connections == 0 {
            return Err(HttpServerConfigError::ZeroMaxConnections);
        }
        if self.read_chunk == 0 {
            return Err(HttpServerConfigError::ZeroReadChunk);
        }
        if self.outbound_drain_batch == 0 {
            return Err(HttpServerConfigError::ZeroOutboundDrainBatch);
        }
        if self.max_stream_tx_bytes == Some(0) {
            return Err(HttpServerConfigError::ZeroMaxStreamTxBytes);
        }
        if self.max_h1_pipelined_requests == 0 {
            return Err(HttpServerConfigError::ZeroMaxH1PipelinedRequests);
        }
        if self.accept_backoff.is_zero() {
            return Err(HttpServerConfigError::ZeroAcceptBackoff);
        }
        self.h1
            .validate()
            .map_err(HttpServerConfigError::InvalidH1Limits)?;
        #[cfg(feature = "http2")]
        self.h2
            .validate()
            .map_err(HttpServerConfigError::InvalidH2Config)?;
        #[cfg(feature = "http3")]
        {
            self.h3
                .validate()
                .map_err(HttpServerConfigError::InvalidH3Config)?;
            if self.udp_bind.is_some() || has_udp_socket {
                let effective = self.quic_tls.as_ref().or(self.tls.as_ref());
                let Some(tls_cfg) = effective else {
                    return Err(HttpServerConfigError::MissingQuicTlsConfig);
                };
                if tls_cfg.quic_server_config().is_none() {
                    return Err(HttpServerConfigError::InvalidQuicTlsConfig(
                        "QUIC requires TLS 1.3 enabled on quic_tls / tls".into(),
                    ));
                }
            }
        }
        #[cfg(not(feature = "http3"))]
        if self.udp_bind.is_some() {
            return Err(HttpServerConfigError::UdpBindRequiresHttp3Feature);
        }
        Ok(())
    }
}

impl fmt::Debug for HttpServerConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = f.debug_struct("HttpServerConfig");
        s.field("tcp_bind", &self.tcp_bind)
            .field("udp_bind", &self.udp_bind)
            .field("max_connections", &self.max_connections)
            .field("read_chunk", &self.read_chunk)
            .field("outbound_drain_batch", &self.outbound_drain_batch)
            .field("max_stream_tx_bytes", &self.max_stream_tx_bytes)
            .field("max_h1_pipelined_requests", &self.max_h1_pipelined_requests)
            .field("tcp_nodelay", &self.tcp_nodelay)
            .field("stop_policy", &self.stop_policy);
        #[cfg(feature = "tls")]
        s.field("has_tls", &self.tls.is_some());
        #[cfg(feature = "http3")]
        s.field("has_quic_tls", &self.quic_tls.is_some());
        s.finish_non_exhaustive()
    }
}

/// Lock-free atomic server telemetry counters shared across TCP connections and the QUIC endpoint.
pub struct HttpServerCounters {
    accepted: CachePadded<AtomicU64>,
    active_tcp_connections: CachePadded<AtomicU64>,
    active_quic_connections: CachePadded<AtomicU64>,
    requests: CachePadded<AtomicU64>,
    streams: CachePadded<AtomicU64>,
    rejected_at_cap: CachePadded<AtomicU64>,
    parse_errors: CachePadded<AtomicU64>,
    tls_errors: CachePadded<AtomicU64>,
    ktls_active: CachePadded<AtomicU64>,
    ktls_fallbacks: CachePadded<AtomicU64>,
    error_format_fallbacks: CachePadded<AtomicU64>,
}

impl Default for HttpServerCounters {
    fn default() -> Self {
        Self::new()
    }
}

impl HttpServerCounters {
    /// Creates zero-initialized counters.
    pub fn new() -> Self {
        Self {
            accepted: CachePadded::new(AtomicU64::new(0)),
            active_tcp_connections: CachePadded::new(AtomicU64::new(0)),
            active_quic_connections: CachePadded::new(AtomicU64::new(0)),
            requests: CachePadded::new(AtomicU64::new(0)),
            streams: CachePadded::new(AtomicU64::new(0)),
            rejected_at_cap: CachePadded::new(AtomicU64::new(0)),
            parse_errors: CachePadded::new(AtomicU64::new(0)),
            tls_errors: CachePadded::new(AtomicU64::new(0)),
            ktls_active: CachePadded::new(AtomicU64::new(0)),
            ktls_fallbacks: CachePadded::new(AtomicU64::new(0)),
            error_format_fallbacks: CachePadded::new(AtomicU64::new(0)),
        }
    }

    #[inline]
    pub fn accepted(&self) -> u64 {
        self.accepted.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn active_connections(&self) -> u64 {
        self.active_tcp_connections.load(Ordering::Relaxed)
            + self.active_quic_connections.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn active_tcp_connections(&self) -> u64 {
        self.active_tcp_connections.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn active_quic_connections(&self) -> u64 {
        self.active_quic_connections.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn requests(&self) -> u64 {
        self.requests.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn streams(&self) -> u64 {
        self.streams.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn rejected_at_cap(&self) -> u64 {
        self.rejected_at_cap.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn parse_errors(&self) -> u64 {
        self.parse_errors.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn tls_errors(&self) -> u64 {
        self.tls_errors.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn ktls_active(&self) -> u64 {
        self.ktls_active.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn ktls_fallbacks(&self) -> u64 {
        self.ktls_fallbacks.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn error_format_fallbacks(&self) -> u64 {
        self.error_format_fallbacks.load(Ordering::Relaxed)
    }

    #[inline]
    pub(crate) fn inc_accepted(&self) {
        self.accepted.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub(crate) fn try_reserve_tcp_connection(&self, max_connections: usize) -> bool {
        let cap = max_connections as u64;
        self.active_tcp_connections
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                if cur < cap { Some(cur + 1) } else { None }
            })
            .is_ok()
    }

    #[inline]
    pub(crate) fn release_tcp_connection(&self) {
        self.active_tcp_connections.fetch_sub(1, Ordering::AcqRel);
    }

    #[cfg(feature = "http3")]
    #[inline]
    pub(crate) fn inc_quic_connection(&self) -> u64 {
        self.active_quic_connections.fetch_add(1, Ordering::AcqRel) + 1
    }

    #[cfg(feature = "http3")]
    #[inline]
    pub(crate) fn dec_quic_connection(&self) {
        self.active_quic_connections.fetch_sub(1, Ordering::AcqRel);
    }

    #[inline]
    pub(crate) fn inc_requests(&self) {
        self.requests.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub(crate) fn inc_streams(&self) {
        self.streams.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub(crate) fn inc_rejected_at_cap(&self) {
        self.rejected_at_cap.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub(crate) fn inc_parse_errors(&self) {
        self.parse_errors.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    #[cfg_attr(not(feature = "tls"), allow(dead_code))]
    pub(crate) fn inc_tls_errors(&self) {
        self.tls_errors.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    #[cfg_attr(not(feature = "tls"), allow(dead_code))]
    pub(crate) fn inc_ktls_active(&self) {
        self.ktls_active.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    #[cfg_attr(not(feature = "tls"), allow(dead_code))]
    pub(crate) fn inc_ktls_fallbacks(&self) {
        self.ktls_fallbacks.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub(crate) fn inc_error_format_fallbacks(&self) {
        self.error_format_fallbacks.fetch_add(1, Ordering::Relaxed);
    }
}

impl fmt::Debug for HttpServerCounters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerCounters")
            .field("accepted", &self.accepted())
            .field("active_connections", &self.active_connections())
            .field("requests", &self.requests())
            .field("streams", &self.streams())
            .field("rejected_at_cap", &self.rejected_at_cap())
            .field("parse_errors", &self.parse_errors())
            .field("tls_errors", &self.tls_errors())
            .field("ktls_active", &self.ktls_active())
            .field("ktls_fallbacks", &self.ktls_fallbacks())
            .field("error_format_fallbacks", &self.error_format_fallbacks())
            .finish()
    }
}

/// Lightweight shutdown and intake-closed barrier attached as a `LatticeSource` once per server.
///
/// Holds registered `on_intake_closed` waiters until the listener socket drops and every active
/// connection refuses new requests and streams, and holds `stopped` waiters until every listener,
/// TCP connection source, and QUIC endpoint has reaped all `AsyncIo` ops and completed its
/// `LatticeSource`. Exposes both queues via `pull()` and `request()` (using
/// `DownstreamSlot::fast_receiver()`), always draining intake waiters before stopped waiters, and
/// completes cleanly once both queues drain after the last [`HttpServerHandle`] drops.
const RUNNING: u8 = 0;
const STOPPING: u8 = 1;
const DETACHING: u8 = 2;

pub(crate) struct StopBarrier {
    pending_components: AtomicUsize,
    dedicated: bool,
    pending_intake: AtomicUsize,
    stop_mode: AtomicU8,
    sentinel_released: AtomicBool,
    sockets: OnceLock<Weak<SocketHandoff>>,
    driver_retired: AtomicBool,
    forced_closed: AtomicBool,
    intake_closed: AtomicBool,
    done: AtomicBool,
    handle_dropped: AtomicBool,
    closing: AtomicBool,
    callbacks: ClosableCount,
    downstream: DownstreamSlot,
    intake_waiters: ReadyQueue,
    waiters: ReadyQueue,
}

impl StopBarrier {
    pub(crate) fn new(initial_components: usize) -> Arc<Self> {
        Self::with_driver(initial_components, false)
    }

    fn with_driver(initial_components: usize, dedicated: bool) -> Arc<Self> {
        Arc::new(Self {
            // +1 sentinel on both counts released when stop is first initiated, preventing
            // premature completion during dynamic per-connection churn.
            pending_components: AtomicUsize::new(initial_components + 1),
            dedicated,
            pending_intake: AtomicUsize::new(initial_components + 1),
            stop_mode: AtomicU8::new(RUNNING),
            sentinel_released: AtomicBool::new(false),
            sockets: OnceLock::new(),
            driver_retired: AtomicBool::new(false),
            forced_closed: AtomicBool::new(false),
            intake_closed: AtomicBool::new(false),
            done: AtomicBool::new(false),
            handle_dropped: AtomicBool::new(false),
            closing: AtomicBool::new(false),
            callbacks: ClosableCount::new(),
            downstream: DownstreamSlot::new(),
            intake_waiters: ReadyQueue::with_pool(8, 2),
            waiters: ReadyQueue::with_pool(8, 2),
        })
    }

    #[inline]
    pub(crate) fn add_component(&self) {
        self.pending_components.fetch_add(1, Ordering::AcqRel);
    }

    #[inline]
    pub(crate) fn add_intake(&self) {
        self.pending_intake.fetch_add(1, Ordering::AcqRel);
    }

    pub(crate) fn register_intake_waiter(&self, intake_closed: FrameBox) {
        self.register(&self.intake_waiters, intake_closed);
    }

    pub(crate) fn register_waiter(&self, stopped: FrameBox) {
        self.register(&self.waiters, stopped);
    }

    fn register(&self, queue: &ReadyQueue, frame: FrameBox) {
        if !self.callbacks.enter() {
            DefaultExecutor::new().run(frame);
            return;
        }
        if let Err(frame) = queue.offer(frame) {
            self.callbacks.leave(1);
            DefaultExecutor::new().run(frame);
        }
    }

    #[inline]
    pub(crate) fn is_intake_closed(&self) -> bool {
        self.intake_closed.load(Ordering::Acquire)
    }

    /// Whether a stop has begun; connection sources arm their stop timeouts only after it.
    pub(crate) fn stop_started(&self) -> bool {
        self.stop_mode.load(Ordering::Acquire) != RUNNING
    }

    pub(crate) fn begin_stop(&self) -> bool {
        self.stop_mode
            .compare_exchange(RUNNING, STOPPING, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }

    pub(super) fn detaching(&self) -> bool {
        self.stop_mode.load(Ordering::Acquire) == DETACHING
    }

    fn handoff(&self) -> Option<Arc<SocketHandoff>> {
        if self.detaching() && !self.forced_closed.load(Ordering::Acquire) {
            self.sockets.get().and_then(Weak::upgrade)
        } else {
            None
        }
    }

    fn begin_detach(&self, sockets: &Arc<SocketHandoff>) -> bool {
        if self.sockets.set(Arc::downgrade(sockets)).is_err() {
            return false;
        }
        self.stop_mode
            .compare_exchange(RUNNING, DETACHING, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }

    fn release_start_sentinel(&self) {
        if !self.sentinel_released.swap(true, Ordering::AcqRel) {
            self.intake_done();
            self.component_done();
        }
    }

    /// Signals that one component has closed intake. Every component must call this before
    /// [`component_done`](Self::component_done) so `intake_closed` is published before `done`.
    pub(crate) fn intake_done(&self) {
        let prev = self.pending_intake.fetch_sub(1, Ordering::AcqRel);
        if prev == 1 {
            self.intake_closed.store(true, Ordering::Release);
        }
    }

    pub(crate) fn component_done(&self) {
        let prev = self.pending_components.fetch_sub(1, Ordering::AcqRel);
        if prev == 1 {
            // Dekker handoff with `mark_handle_dropped`: whichever sees both flags true starts
            // graceful drain-before-complete on both waiter queues.
            self.done.store(true, Ordering::SeqCst);
            if self.handle_dropped.load(Ordering::SeqCst)
                || self.detaching()
                || self.forced_closed.load(Ordering::SeqCst)
            {
                self.begin_closing();
            }
        }
    }

    /// Called once when the last [`HttpServerHandle`] drops; allows the barrier source to complete
    /// once `done == true` and all registered intake and stop waiters have drained.
    pub(crate) fn mark_handle_dropped(&self) {
        self.handle_dropped.store(true, Ordering::SeqCst);
        if self.done.load(Ordering::SeqCst) {
            self.begin_closing();
        }
    }

    fn begin_closing(&self) {
        self.closing.store(true, Ordering::SeqCst);
        if !self.dedicated {
            self.try_complete();
        }
    }

    fn abandon(&self) {
        self.forced_closed.store(true, Ordering::SeqCst);
        if let Some(sockets) = self.sockets.get().and_then(Weak::upgrade) {
            sockets.discard();
        }
        if self.done.load(Ordering::SeqCst) {
            self.begin_closing();
        }
    }

    fn try_complete(&self) {
        if self.callbacks.close_if_empty() {
            self.downstream.complete_and_fire();
        }
    }

    fn drain(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0
            || !self.is_intake_closed()
            || self.downstream.is_complete()
            || (self.forced_closed.load(Ordering::Acquire) && !self.done.load(Ordering::Acquire))
        {
            return 0;
        }
        let mut count = self.intake_waiters.pull_items(consumer, stop, demand);
        let remaining = demand.saturating_sub(count);
        if remaining > 0 && self.done.load(Ordering::Acquire) && !self.intake_waiters.has_ready() {
            count += self.waiters.pull_items(consumer, stop, remaining);
        }
        self.callbacks.leave(count);
        if !self.dedicated && self.closing.load(Ordering::SeqCst) {
            self.try_complete();
        }
        count
    }
}

impl LatticeSource for StopBarrier {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.drain(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        if let Some(downstream) = self.downstream.fast_receiver() {
            self.drain(&mut |frame| downstream.push(frame), &mut |_| false, demand);
        }
    }

    fn complete(&self) {
        self.forced_closed.store(true, Ordering::Release);
        self.callbacks.close();
        self.intake_waiters.close_now();
        self.waiters.close_now();
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

/// Type-erased control dispatch held by [`HttpServerHandle`] so the handle does not carry `<H>`.
trait ServerControl: Send + Sync {
    fn stop_manual(&self);
    fn is_request_frame(&self, frame: &FrameBox) -> bool;
    fn adopt_tcp(&self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)>;
    #[cfg(feature = "tls")]
    fn reload_tls(&self, config: Arc<TlsServerConfig>);
    #[cfg(feature = "http3")]
    fn reload_quic_tls(&self, config: Arc<TlsServerConfig>);
    fn initiate_stop(&self, policy: StopPolicy);
    fn escalate_now(&self);
}

struct ServerControlImpl<H: HttpService> {
    listener: Weak<TcpListenerSource<H>>,
    /// Snapshot of live TCP connections published when `TcpListenerSource::finish_stop` completes,
    /// so a later `escalate_now()` still reaches active connections after the listener detaches.
    final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>>,
    escalated_flag: Arc<AtomicBool>,
    #[cfg(feature = "http3")]
    quic: Weak<QuicEndpointSource<H>>,
}

impl<H: HttpService> ServerControl for ServerControlImpl<H> {
    fn stop_manual(&self) {
        self.initiate_stop(StopPolicy::immediate());
        self.escalate_now();
        if let Some(listener) = self.listener.upgrade() {
            listener.stop_manual_connections();
        }
    }

    fn is_request_frame(&self, frame: &FrameBox) -> bool {
        frame.downcast_ref::<HttpFrame<H>>().is_some()
    }

    fn adopt_tcp(&self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)> {
        match self.listener.upgrade() {
            Some(listener) => listener.adopt_tcp(stream),
            None => Err((io::Error::from(io::ErrorKind::Unsupported), stream)),
        }
    }

    #[cfg(feature = "tls")]
    fn reload_tls(&self, config: Arc<TlsServerConfig>) {
        if let Some(listener) = self.listener.upgrade() {
            listener.reload_tls(Arc::clone(&config));
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::ReloadTls(config));
        }
    }

    #[cfg(feature = "http3")]
    fn reload_quic_tls(&self, config: Arc<TlsServerConfig>) {
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::ReloadTls(config));
        }
    }

    fn initiate_stop(&self, policy: StopPolicy) {
        if let Some(listener) = self.listener.upgrade() {
            listener.stop_with(policy);
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::DrainOrStop(policy));
        }
    }

    fn escalate_now(&self) {
        self.escalated_flag.store(true, Ordering::SeqCst);
        // Symmetric Dekker pair with `TcpListenerSource::finish_stop` (`final_conns.set`,
        // `fence(SeqCst)`, `escalated_flag.load(SeqCst)`): `OnceLock::get` is Acquire, not
        // SeqCst, so this fence is required to forbid both sides missing each other's write.
        fence(Ordering::SeqCst);
        if let Some(listener) = self.listener.upgrade() {
            listener.escalate_now();
        }
        if let Some(conns) = self.final_conns.get() {
            for weak_conn in conns {
                if let Some(conn) = weak_conn.upgrade() {
                    conn.post_control(ConnControl::EscalateNow);
                }
            }
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = self.quic.upgrade() {
            quic.post_control(QuicControl::EscalateNow);
        }
    }
}

struct HandleInner {
    tcp_addr: Option<SocketAddr>,
    udp_addr: Option<SocketAddr>,
    counters: Arc<HttpServerCounters>,
    default_stop_policy: StopPolicy,
    barrier: Arc<StopBarrier>,
    control: Box<dyn ServerControl>,
    driver: Weak<ServerDriver>,
}

impl Drop for HandleInner {
    fn drop(&mut self) {
        if self.barrier.begin_stop() {
            self.control.initiate_stop(StopPolicy::immediate());
            self.barrier.release_start_sentinel();
        }
        self.barrier.mark_handle_dropped();
    }
}

/// Clonable handle to a running [`EuhedralHttpServer`].
///
/// Provides bound addresses, live counters, lock-free TLS reload, and idempotent graceful or
/// immediate shutdown (`ES-6`, `ES-7`).
#[derive(Clone)]
pub struct HttpServerHandle {
    inner: Arc<HandleInner>,
}

impl HttpServerHandle {
    /// Bound local TCP address, if HTTP/1.1 / HTTP/2 TCP listening was enabled.
    #[inline]
    pub fn tcp_addr(&self) -> Option<SocketAddr> {
        self.inner.tcp_addr
    }

    /// Bound local UDP address, if HTTP/3 QUIC listening was enabled.
    #[inline]
    pub fn udp_addr(&self) -> Option<SocketAddr> {
        self.inner.udp_addr
    }

    /// Shared lock-free server counters.
    #[inline]
    pub fn counters(&self) -> &Arc<HttpServerCounters> {
        &self.inner.counters
    }

    /// Publishes a new immutable [`TlsServerConfig`] snapshot onto the TCP listener and QUIC
    /// endpoint without locks (`ES-7`).
    #[cfg(feature = "tls")]
    pub fn reload_tls(&self, config: Arc<TlsServerConfig>) {
        self.inner.control.reload_tls(config);
    }

    /// Publishes a new immutable QUIC [`TlsServerConfig`] snapshot onto the HTTP/3 endpoint
    /// without locks (`ES-7`).
    #[cfg(feature = "http3")]
    pub fn reload_quic_tls(&self, config: Arc<TlsServerConfig>) {
        self.inner.control.reload_quic_tls(config);
    }

    /// Registers `intake_closed` to be delivered once the server stops accepting new connections
    /// and every open HTTP/1.1, HTTP/2, and HTTP/3 connection refuses new requests and streams
    /// (including HTTP/2 and HTTP/3 Phase 2 `GOAWAY` when `StopPolicy::goaway_rtt_grace > 0`).
    ///
    /// Delivered before `stopped` while in-flight requests and streams continue draining.
    /// May be called before or after `stop` / `stop_with` / `stop_now`; if intake is already
    /// closed, `intake_closed` is delivered on the next drive. After a completed detach, it
    /// executes on the registering thread. Idempotent and thread safe.
    pub fn on_intake_closed(&self, intake_closed: FrameBox) {
        self.inner.barrier.register_intake_waiter(intake_closed);
    }

    /// Returns `true` once server intake has closed (listener dropped and all open connections
    /// refusing new requests and streams). Thread safe.
    #[inline]
    pub fn is_intake_closed(&self) -> bool {
        self.inner.barrier.is_intake_closed()
    }

    /// Stops the server using `HttpServerConfig::stop_policy` and delivers `stopped` once drained.
    /// Idempotent (`ES-6`).
    pub fn stop(&self, stopped: FrameBox) {
        self.stop_with(self.inner.default_stop_policy, stopped);
    }

    /// Stops the server using an explicit `policy` override and delivers `stopped` once drained.
    /// Idempotent (`ES-6`); calling with `drain_limit = Some(Duration::ZERO)` escalates any
    /// already-running graceful drain immediately. After a completed detach, `stopped`
    /// executes on the registering thread.
    pub fn stop_with(&self, policy: StopPolicy, stopped: FrameBox) {
        self.inner.barrier.register_waiter(stopped);
        if self.inner.barrier.begin_stop() {
            self.inner.control.initiate_stop(policy);
            self.inner.barrier.release_start_sentinel();
        } else if policy.drain_limit == Some(Duration::ZERO) {
            self.inner.control.escalate_now();
        }
    }

    /// Stops the server under `policy` and reserves the bound sockets for reuse.
    ///
    /// May be called once across all handle clones. A preceding stop or detach is refused.
    /// On Windows, use a server started with dedicated I/O through the manual API.
    pub fn detach(&self, policy: StopPolicy) -> io::Result<HttpServerDetach> {
        if self.inner.barrier.is_complete() {
            return Err(io::Error::new(
                io::ErrorKind::NotConnected,
                "the HTTP server has closed",
            ));
        }
        let driver = self.inner.driver.upgrade();
        #[cfg(windows)]
        if driver.is_none() {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "Windows HTTP detach requires a server started with dedicated I/O",
            ));
        }
        let sockets = Arc::new(SocketHandoff::default());
        if !self.inner.barrier.begin_detach(&sockets) {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "HTTP server shutdown has started",
            ));
        }
        self.inner.control.initiate_stop(policy);
        self.inner.barrier.release_start_sentinel();
        Ok(HttpServerDetach {
            barrier: self.inner.barrier.clone(),
            sockets,
            dedicated: driver.is_some(),
            expected_tcp: self.inner.tcp_addr.is_some(),
            expected_udp: self.inner.udp_addr.is_some(),
        })
    }

    /// Immediately stops the server (`drain_limit = Some(Duration::ZERO)`) and delivers `stopped`
    /// once every `AsyncIo` operation has reaped and every source has completed.
    pub fn stop_now(&self, stopped: FrameBox) {
        self.stop_with(StopPolicy::immediate(), stopped);
    }
}

impl fmt::Debug for HttpServerHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerHandle")
            .field("tcp_addr", &self.inner.tcp_addr)
            .field("udp_addr", &self.inner.udp_addr)
            .field("counters", &self.inner.counters)
            .finish()
    }
}

/// Type alias for [`HttpServerConfig`].
pub type ServerConfig = HttpServerConfig;

/// Type alias for [`HttpServerHandle`].
pub type ServerHandle = HttpServerHandle;

/// Type alias for [`HttpServerCounters`].
pub type ServerCounters = HttpServerCounters;

/// Entry point for starting a multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice server.
#[derive(Debug)]
pub struct EuhedralHttpServer;

impl EuhedralHttpServer {
    /// Validates `config`, binds configured TCP/UDP listeners, attaches all server
    /// `LatticeSource`s to `lattice`, and returns an [`HttpServerHandle`].
    ///
    /// `io` must already be attached to `lattice` by the caller. Timeouts (accept back-off, drain
    /// limits, QUIC timers) read `clock`: pass [`Clock::wall`] unless a test steps time.
    pub fn serve<H: HttpService>(
        config: HttpServerConfig,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        Self::serve_inner(
            config,
            &mut None,
            #[cfg(feature = "http3")]
            &mut None,
            Some(lattice),
            None,
            io,
            clock,
            service,
        )
    }

    /// Validates `config`, adopts a caller-supplied pre-bound TCP `listener` (along with any
    /// configured `udp_bind`), attaches all server `LatticeSource`s to `lattice`, and returns an
    /// [`HttpServerHandle`].
    ///
    /// Refuses with `ErrorKind::InvalidInput` ([`HttpServerConfigError::ConflictingTcpBind`]) if
    /// `config.tcp_bind` is `Some(_)`. On Windows, `listener` must be an overlapped socket (which
    /// `std::net::TcpListener::bind` produces by default).
    pub fn serve_with_listener<H: HttpService>(
        config: HttpServerConfig,
        listener: TcpListener,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        Self::serve_inner(
            config,
            &mut Some(listener),
            #[cfg(feature = "http3")]
            &mut None,
            Some(lattice),
            None,
            io,
            clock,
            service,
        )
    }

    /// Binds a server that the caller drives on its own thread.
    pub fn serve_manual<H: HttpService>(
        config: HttpServerConfig,
        options: AsyncIoOptions,
        clock: Clock,
        service: H,
    ) -> io::Result<ManualHttpServer> {
        Self::start_manual(config, &mut None, options, clock, service)
    }

    /// Starts a caller-driven server with a prebound TCP listener.
    pub fn serve_manual_with_listener<H: HttpService>(
        config: HttpServerConfig,
        listener: TcpListener,
        options: AsyncIoOptions,
        clock: Clock,
        service: H,
    ) -> Result<ManualHttpServer, (io::Error, TcpListener)> {
        let mut listener = Some(listener);
        Self::start_manual(config, &mut listener, options, clock, service)
            .map_err(|error| (error, listener.expect("refusal preserves the TCP listener")))
    }

    fn start_manual<H: HttpService>(
        config: HttpServerConfig,
        listener: &mut Option<TcpListener>,
        options: AsyncIoOptions,
        clock: Clock,
        service: H,
    ) -> io::Result<ManualHttpServer> {
        let driver = ServerDriver::new(AsyncIo::unattached(options)?);
        let handle = Self::serve_inner(
            config,
            listener,
            #[cfg(feature = "http3")]
            &mut None,
            None,
            Some(&driver),
            driver.io(),
            clock,
            service,
        )?;
        Ok(ManualHttpServer {
            handle,
            driver: Some(driver),
        })
    }

    /// Starts a caller-driven server on sockets returned by a completed detach.
    ///
    /// Leave the matching bind addresses unset in `config` to reuse the sockets.
    pub fn serve_manual_with_sockets<H: HttpService>(
        config: HttpServerConfig,
        mut sockets: HttpServerSockets,
        clock: Clock,
        service: H,
    ) -> Result<ManualHttpServer, (io::Error, HttpServerSockets)> {
        let driver = match &sockets.driver {
            Some(driver) => Arc::clone(driver),
            None => match AsyncIo::unattached(AsyncIoOptions::default()) {
                Ok(io) => ServerDriver::new(io),
                Err(error) => return Err((error, sockets)),
            },
        };
        match Self::serve_inner(
            config,
            &mut sockets.tcp,
            #[cfg(feature = "http3")]
            &mut sockets.udp,
            None,
            Some(&driver),
            driver.io(),
            clock,
            service,
        ) {
            Ok(handle) => Ok(ManualHttpServer {
                handle,
                driver: Some(driver),
            }),
            Err(error) => Err((error, sockets)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn serve_inner<H: HttpService>(
        config: HttpServerConfig,
        prebound_listener: &mut Option<TcpListener>,
        #[cfg(feature = "http3")] prebound_udp: &mut Option<BoundUdp>,
        lattice: Option<&Arc<ControlPlaneLattice>>,
        driver: Option<&Arc<ServerDriver>>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        let has_prebound = prebound_listener.is_some();
        #[cfg(feature = "http3")]
        let has_prebound_udp = prebound_udp.is_some();
        #[cfg(not(feature = "http3"))]
        let has_prebound_udp = false;
        if has_prebound_udp && config.udp_bind.is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "udp_bind conflicts with the prebound UDP socket",
            ));
        }
        config
            .validate_with_sockets(has_prebound, has_prebound_udp)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        if clock.now().checked_add(config.accept_backoff).is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                HttpServerConfigError::AcceptBackoffOutOfRange,
            ));
        }

        let counters = Arc::new(HttpServerCounters::new());
        let shared_config = Arc::new(config);

        let has_tcp = has_prebound || shared_config.tcp_bind.is_some();
        #[cfg(feature = "http3")]
        let has_udp = shared_config.udp_bind.is_some() || has_prebound_udp;
        #[cfg(not(feature = "http3"))]
        let has_udp = false;

        let initial_components = usize::from(has_tcp) + usize::from(has_udp);
        let barrier = if driver.is_some() {
            StopBarrier::with_driver(initial_components, true)
        } else {
            StopBarrier::new(initial_components)
        };
        let final_conns: Arc<OnceLock<Vec<Weak<TcpConnSource<H>>>>> = Arc::new(OnceLock::new());
        let escalated_flag = Arc::new(AtomicBool::new(false));

        // 1. Prepare ALL sockets (TCP + UDP) BEFORE attaching any source to the lattice or
        //    starting AsyncIo operations, so a bind failure leaks zero resources.
        #[cfg(feature = "http3")]
        let mut bound_udp = match shared_config.udp_bind {
            Some(addr) => Some(QuicEndpointSource::<H>::bind_socket(io, addr)?),
            None => None,
        };
        #[cfg(feature = "http3")]
        let udp = if has_prebound_udp {
            &mut *prebound_udp
        } else {
            &mut bound_udp
        };
        #[cfg(feature = "http3")]
        let (quic, udp_addr) = if udp.is_some() {
            let (src, local_addr) = QuicEndpointSource::from_socket(
                udp,
                Arc::clone(&shared_config),
                service.clone(),
                io,
                clock.clone(),
                Arc::clone(&counters),
                Arc::clone(&barrier),
            )?;
            (Some(src), Some(local_addr))
        } else {
            (None, None)
        };

        #[cfg(not(feature = "http3"))]
        let udp_addr = None;

        let listener = if has_prebound {
            TcpListenerSource::from_listener(
                prebound_listener,
                Arc::clone(&shared_config),
                service.clone(),
                lattice.map_or_else(Weak::new, Arc::downgrade),
                driver.map_or_else(Weak::new, Arc::downgrade),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&counters),
                Arc::clone(&barrier),
                Arc::clone(&final_conns),
                Arc::clone(&escalated_flag),
            )
            .map(Some)
        } else if let Some(bind_addr) = shared_config.tcp_bind {
            TcpListenerSource::bind_and_start(
                bind_addr,
                Arc::clone(&shared_config),
                service.clone(),
                lattice.map_or_else(Weak::new, Arc::downgrade),
                driver.map_or_else(Weak::new, Arc::downgrade),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&counters),
                Arc::clone(&barrier),
                Arc::clone(&final_conns),
                Arc::clone(&escalated_flag),
            )
            .map(Some)
        } else {
            Ok(None)
        };

        let (listener, tcp_addr) = match listener {
            Ok(Some((source, addr))) => (Some(source), Some(addr)),
            Ok(None) => (None, None),
            Err(error) => {
                #[cfg(feature = "http3")]
                if has_prebound_udp && let Some(quic) = &quic {
                    *prebound_udp = quic.take_unstarted_socket();
                }
                return Err(error);
            }
        };

        // 2. Attach sources to the lattice; on any error, cleanly stop/detach already-attached
        //    sources before returning `Err`.
        if let Some(driver) = driver {
            driver.add(barrier.clone());
            if let Some(src) = &listener {
                driver.add(src.clone());
            }
            #[cfg(feature = "http3")]
            if let Some(src) = &quic {
                driver.add(src.clone());
            }
        } else if let Some(lattice) = lattice {
            lattice
                .add_upstream(barrier.clone())
                .map_err(|err| io::Error::other(format!("attach server stop barrier: {err}")))?;

            let mut listener_attached = false;
            if let Some(src) = &listener {
                if let Err(err) = lattice.add_upstream(src.clone()) {
                    barrier.complete();
                    return Err(io::Error::other(format!("attach TCP listener: {err}")));
                }
                listener_attached = true;
            }

            #[cfg(feature = "http3")]
            if let Some(src) = &quic
                && let Err(err) = lattice.add_upstream(src.clone())
            {
                if listener_attached && let Some(l) = &listener {
                    l.stop_with(StopPolicy::immediate());
                }
                barrier.complete();
                return Err(io::Error::other(format!("attach QUIC endpoint: {err}")));
            }
            #[cfg(not(feature = "http3"))]
            let _ = listener_attached;
        }

        // 3. All binds and attachments succeeded: start accept/recv loops now.
        if let Some(src) = &listener {
            src.kick_start();
        }
        #[cfg(feature = "http3")]
        if let Some(src) = &quic {
            src.kick_start();
        }

        let default_stop_policy = shared_config.stop_policy;
        let control = Box::new(ServerControlImpl {
            listener: listener.as_ref().map_or_else(Weak::new, Arc::downgrade),
            final_conns,
            escalated_flag,
            #[cfg(feature = "http3")]
            quic: quic.as_ref().map_or_else(Weak::new, Arc::downgrade),
        });

        Ok(HttpServerHandle {
            inner: Arc::new(HandleInner {
                tcp_addr,
                udp_addr,
                counters,
                default_stop_policy,
                barrier,
                control,
                driver: driver.map_or_else(Weak::new, Arc::downgrade),
            }),
        })
    }
}
