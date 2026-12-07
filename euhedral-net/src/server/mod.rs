//! Multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice server (`EuhedralHttpServer`).
//!
//! Runs over `ControlPlaneLattice` and `AsyncIo` with `#![forbid(unsafe_code)]`
//! and zero locks on steady-state request/stream paths:
//! - TCP connections are distributed by `listener` across pre-attached `ConnGroupSource<H>`
//!   shards (`ConnectionSharding::PerWorker` / `Fixed`) or per-connection sources
//!   (`ConnectionSharding::PerConnection`), supporting plain HTTP/1.1, `h2c` prior knowledge,
//!   userspace TLS, and race-free Linux kTLS (`SOL_TLS`) cutover.
//! - QUIC / HTTP/3 connections run inside `quic::QuicEndpointSource` over `AsyncIo` UDP
//!   sockets with GSO fallback, GRO splitting, and a single endpoint timer multiplexed via
//!   `H3EndpointCore`'s `IndexedHeap<Instant>`.
//! - Shutdown follows a deterministic four-phase [`StopPolicy`] cascade, offering the
//!   caller's `stopped` frame only after every `AsyncIo` operation has reaped and every server
//!   `LatticeSource` has completed.

use std::error::Error;
use std::fmt;
use std::io;
use std::net::{SocketAddr, TcpListener};
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, fence};
use std::time::Duration;

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::FrameSink;
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_graph::clock::Clock;
use euhedral_io::AsyncIo;

use crate::error::{DefaultErrorReplyFormatter, ErrorReplyFormatter};
use crate::frame::HttpService;
use crate::message::HeaderValue;
use crate::proto::h1::{H1Limits, H1LimitsError};
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Config, H2ConfigError};
#[cfg(feature = "http3")]
use crate::proto::h3::{H3Config, H3ConfigError};
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;

mod conn;
mod listener;
#[cfg(feature = "http3")]
mod quic;
#[cfg(test)]
#[path = "../../tests/unit/server_support.rs"]
mod test_support;

use conn::{ConnGroupSource, ShardControl};
use listener::TcpListenerSource;
#[cfg(feature = "http3")]
use quic::{QuicControl, QuicEndpointSource};

/// Default number of outbound commands drained per connection on each shard turn.
pub const DEFAULT_OUTBOUND_DRAIN_BATCH: usize = 32;

/// Default bounded `OutboundCmd` queue capacity per shard or QUIC endpoint.
pub const DEFAULT_MAX_OUTBOUND_CMDS: usize = 1024;

/// Default read chunk size in bytes for TCP `recv_frame_with` / `recv_tls_frame_with`.
pub const DEFAULT_READ_CHUNK: usize = 16 * 1024;

/// Default per-stream cap in bytes on unsent outbound response body data on
/// [`ServerStreamSender`](crate::ServerStreamSender).
pub const DEFAULT_MAX_STREAM_TX_BYTES: usize = 1024 * 1024;

/// How accepted TCP connections are mapped onto `LatticeSource` shards.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ConnectionSharding {
    /// Pre-attaches one `ConnGroupSource<H>` per lattice worker at `serve()` startup (default),
    /// taking zero `add_upstream` locks on `accept`.
    #[default]
    PerWorker,
    /// Pre-attaches an explicit number of `ConnGroupSource<H>` shards at `serve()` startup.
    Fixed(NonZeroUsize),
    /// Attaches a dedicated single-connection source per accepted TCP socket.
    PerConnection,
}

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
    /// `max_outbound_cmds` was zero.
    ZeroMaxOutboundCmds,
    /// `max_stream_tx_bytes` was set to `Some(0)`.
    ZeroMaxStreamTxBytes,
    /// `accept_backoff` was zero.
    ZeroAcceptBackoff,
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
            Self::ZeroMaxOutboundCmds => f.write_str("max_outbound_cmds must be at least 1, got 0"),
            Self::ZeroMaxStreamTxBytes => {
                f.write_str("max_stream_tx_bytes must be at least 1 when set, got 0")
            }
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
    /// How accepted TCP connections map onto lattice shard sources.
    pub sharding: ConnectionSharding,
    /// Maximum concurrent TCP connections across the server.
    pub max_connections: usize,
    /// Per-`recv` buffer size in bytes.
    pub read_chunk: usize,
    /// Maximum `OutboundCmd` items drained per connection per shard turn.
    pub outbound_drain_batch: usize,
    /// Bounded capacity of each shard/endpoint `OutboundCmd` queue.
    pub max_outbound_cmds: usize,
    /// Per-stream cap in bytes on unsent outbound response body data (`None` disables the cap).
    pub max_stream_tx_bytes: Option<usize>,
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
            sharding: ConnectionSharding::PerWorker,
            max_connections: 1024,
            read_chunk: DEFAULT_READ_CHUNK,
            outbound_drain_batch: DEFAULT_OUTBOUND_DRAIN_BATCH,
            max_outbound_cmds: DEFAULT_MAX_OUTBOUND_CMDS,
            max_stream_tx_bytes: Some(DEFAULT_MAX_STREAM_TX_BYTES),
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
        self.validate_with_listener(false)
    }

    pub(crate) fn validate_with_listener(
        &self,
        has_tcp_listener: bool,
    ) -> Result<(), HttpServerConfigError> {
        if has_tcp_listener {
            if self.tcp_bind.is_some() {
                return Err(HttpServerConfigError::ConflictingTcpBind);
            }
        } else if self.tcp_bind.is_none() && self.udp_bind.is_none() {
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
        if self.max_outbound_cmds == 0 {
            return Err(HttpServerConfigError::ZeroMaxOutboundCmds);
        }
        if self.max_stream_tx_bytes == Some(0) {
            return Err(HttpServerConfigError::ZeroMaxStreamTxBytes);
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
            if self.udp_bind.is_some() {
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
            .field("sharding", &self.sharding)
            .field("max_connections", &self.max_connections)
            .field("read_chunk", &self.read_chunk)
            .field("outbound_drain_batch", &self.outbound_drain_batch)
            .field("max_outbound_cmds", &self.max_outbound_cmds)
            .field("max_stream_tx_bytes", &self.max_stream_tx_bytes)
            .field("tcp_nodelay", &self.tcp_nodelay)
            .field("stop_policy", &self.stop_policy);
        #[cfg(feature = "tls")]
        s.field("has_tls", &self.tls.is_some());
        #[cfg(feature = "http3")]
        s.field("has_quic_tls", &self.quic_tls.is_some());
        s.finish_non_exhaustive()
    }
}

/// Lock-free atomic server telemetry counters shared across TCP shards and the QUIC endpoint.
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

/// Lock-free Phase 4 completion barrier ensuring `stopped: FrameBox` is delivered only after
/// every listener, TCP shard, and QUIC endpoint has reaped all `AsyncIo` ops and completed its
/// `LatticeSource`.
pub(crate) struct StopBarrier {
    pending_components: AtomicUsize,
    stop_started: AtomicBool,
    done: AtomicBool,
    waiters_tx: Producer<FrameBox, Multi>,
    waiters_rx: euhedral_core::generics::SourceCell<Consumer<FrameBox, Single>>,
    notify_sink: Arc<QueueIngestSink>,
}

impl StopBarrier {
    fn new(initial_components: usize, notify_sink: Arc<QueueIngestSink>) -> Arc<Self> {
        let q = MpscQueue::<FrameBox>::with_pool(8, 2);
        Arc::new(Self {
            // +1 sentinel released when stop is first initiated, preventing premature completion
            // during dynamic `PerConnection` shard churn.
            pending_components: AtomicUsize::new(initial_components + 1),
            stop_started: AtomicBool::new(false),
            done: AtomicBool::new(false),
            waiters_tx: q.producer(),
            waiters_rx: euhedral_core::generics::SourceCell::new(q.consumer()),
            notify_sink,
        })
    }

    #[inline]
    pub(crate) fn add_component(&self) {
        self.pending_components.fetch_add(1, Ordering::AcqRel);
    }

    pub(crate) fn register_waiter(&self, stopped: FrameBox) {
        let _ = self.waiters_tx.offer(stopped);
        fence(Ordering::SeqCst);
        if self.done.load(Ordering::SeqCst) {
            self.drain_waiters();
        }
    }

    /// Whether a stop has begun; shards arm their stop timeouts only after it.
    pub(crate) fn stop_started(&self) -> bool {
        self.stop_started.load(Ordering::Acquire)
    }

    pub(crate) fn begin_stop(&self) -> bool {
        !self.stop_started.swap(true, Ordering::AcqRel)
    }

    pub(crate) fn component_done(&self) {
        let prev = self.pending_components.fetch_sub(1, Ordering::AcqRel);
        if prev == 1 {
            self.done.store(true, Ordering::SeqCst);
            self.drain_waiters();
        }
    }

    fn drain_waiters(&self) {
        loop {
            let Some(mut rx) = self.waiters_rx.try_enter() else {
                return;
            };
            while let Some(frame) = rx.poll() {
                let _ = self.notify_sink.offer(frame);
            }
            rx.release_seq_cst();
            if self.waiters_tx.is_empty() {
                break;
            }
        }
    }
}

impl Drop for StopBarrier {
    fn drop(&mut self) {
        // Only close the shared notification sink once the handle AND every server component have
        // dropped their `Arc<StopBarrier>`, ensuring `on_drain`, `on_cancel`, and `stopped` frames
        // offered during shutdown are never dropped prematurely.
        self.notify_sink.complete_gracefully();
    }
}

/// Type-erased control dispatch held by [`HttpServerHandle`] so the handle does not carry `<H>`.
trait ServerControl: Send + Sync {
    #[cfg(feature = "tls")]
    fn reload_tls(&self, config: Arc<TlsServerConfig>);
    #[cfg(feature = "http3")]
    fn reload_quic_tls(&self, config: Arc<TlsServerConfig>);
    fn initiate_stop(&self, policy: StopPolicy);
    fn escalate_now(&self);
}

struct ServerControlImpl<H: HttpService> {
    listener: Option<Arc<TcpListenerSource<H>>>,
    tcp_shards: Vec<Arc<ConnGroupSource<H>>>,
    #[cfg(feature = "http3")]
    quic: Option<Arc<QuicEndpointSource<H>>>,
}

impl<H: HttpService> ServerControl for ServerControlImpl<H> {
    #[cfg(feature = "tls")]
    fn reload_tls(&self, config: Arc<TlsServerConfig>) {
        if let Some(listener) = &self.listener {
            listener.reload_tls(Arc::clone(&config));
        }
        for shard in &self.tcp_shards {
            shard.post_control(ShardControl::ReloadTls(Arc::clone(&config)));
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = &self.quic {
            quic.post_control(QuicControl::ReloadTls(config));
        }
    }

    #[cfg(feature = "http3")]
    fn reload_quic_tls(&self, config: Arc<TlsServerConfig>) {
        if let Some(quic) = &self.quic {
            quic.post_control(QuicControl::ReloadTls(config));
        }
    }

    fn initiate_stop(&self, policy: StopPolicy) {
        // TCP listener stops first and forwards `DrainOrStop` to all TCP shards once its last
        // `accept` op has reaped, guaranteeing zero accepted sockets race Phase 4 shutdown.
        if let Some(listener) = &self.listener {
            listener.stop_with(policy);
        } else {
            for shard in &self.tcp_shards {
                shard.post_control(ShardControl::DrainOrStop(policy));
            }
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = &self.quic {
            quic.post_control(QuicControl::DrainOrStop(policy));
        }
    }

    fn escalate_now(&self) {
        if let Some(listener) = &self.listener {
            listener.escalate_now();
        }
        for shard in &self.tcp_shards {
            shard.post_control(ShardControl::EscalateNow);
        }
        #[cfg(feature = "http3")]
        if let Some(quic) = &self.quic {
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
}

impl Drop for HandleInner {
    fn drop(&mut self) {
        if self.barrier.begin_stop() {
            self.control.initiate_stop(StopPolicy::immediate());
            self.barrier.component_done();
        }
    }
}

/// Clonable handle to a running [`EuhedralHttpServer`].
///
/// Provides bound addresses, live counters, lock-free TLS reload via `ControlInbox`, and
/// idempotent graceful or immediate shutdown (`ES-6`, `ES-7`).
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

    /// Publishes a new immutable [`TlsServerConfig`] snapshot onto every TCP shard's and QUIC
    /// endpoint's non-refusable `ControlInbox` without locks (`ES-7`).
    #[cfg(feature = "tls")]
    pub fn reload_tls(&self, config: Arc<TlsServerConfig>) {
        self.inner.control.reload_tls(config);
    }

    /// Publishes a new immutable QUIC [`TlsServerConfig`] snapshot onto the HTTP/3 endpoint's
    /// non-refusable `ControlInbox` without locks (`ES-7`).
    #[cfg(feature = "http3")]
    pub fn reload_quic_tls(&self, config: Arc<TlsServerConfig>) {
        self.inner.control.reload_quic_tls(config);
    }

    /// Stops the server using `HttpServerConfig::stop_policy` and offers `stopped` once drained.
    /// Idempotent (`ES-6`).
    pub fn stop(&self, stopped: FrameBox) {
        self.stop_with(self.inner.default_stop_policy, stopped);
    }

    /// Stops the server using an explicit `policy` override and offers `stopped` once drained.
    /// Idempotent (`ES-6`); calling with `drain_limit = Some(Duration::ZERO)` escalates any
    /// already-running graceful drain immediately.
    pub fn stop_with(&self, policy: StopPolicy, stopped: FrameBox) {
        self.inner.barrier.register_waiter(stopped);
        if self.inner.barrier.begin_stop() {
            self.inner.control.initiate_stop(policy);
            self.inner.barrier.component_done();
        } else if policy.drain_limit == Some(Duration::ZERO) {
            self.inner.control.escalate_now();
        }
    }

    /// Immediately stops the server (`drain_limit = Some(Duration::ZERO)`) and offers `stopped`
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

struct QueueFrameSink(Arc<QueueIngestSink>);

impl FrameSink for QueueFrameSink {
    #[inline]
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.0.offer(frame)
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
    /// `io` must already be attached to `lattice` by the caller. Timeouts (accept back-off, drain limits, QUIC
    /// timers) read `clock`: pass [`Clock::wall`] unless a test steps time.
    pub fn serve<H: HttpService>(
        config: HttpServerConfig,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        Self::serve_inner(config, None, lattice, io, clock, service)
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
        Self::serve_inner(config, Some(listener), lattice, io, clock, service)
    }

    fn serve_inner<H: HttpService>(
        config: HttpServerConfig,
        prebound_listener: Option<TcpListener>,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        service: H,
    ) -> io::Result<HttpServerHandle> {
        let has_prebound = prebound_listener.is_some();
        config
            .validate_with_listener(has_prebound)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        let notify_sink = Arc::new(QueueIngestSink::new());
        let frame_sink: Arc<dyn FrameSink> = Arc::new(QueueFrameSink(Arc::clone(&notify_sink)));

        let counters = Arc::new(HttpServerCounters::new());
        let shared_config = Arc::new(config);

        let has_tcp = has_prebound || shared_config.tcp_bind.is_some();
        let tcp_shard_count = if has_tcp {
            match shared_config.sharding {
                ConnectionSharding::PerWorker => {
                    let live = lattice.active_workers();
                    if live > 0 {
                        live
                    } else {
                        lattice.config().allowed_cpus.len().max(1)
                    }
                }
                ConnectionSharding::Fixed(n) => n.get(),
                ConnectionSharding::PerConnection => 0,
            }
        } else {
            0
        };

        #[cfg(feature = "http3")]
        let has_udp = shared_config.udp_bind.is_some();
        #[cfg(not(feature = "http3"))]
        let has_udp = false;

        let initial_components = usize::from(has_tcp) + tcp_shard_count + usize::from(has_udp);
        let barrier = StopBarrier::new(initial_components, Arc::clone(&notify_sink));

        // 1. Construct TCP shards and prepare ALL sockets (TCP + UDP) BEFORE attaching any source to
        //    the lattice or starting AsyncIo operations, so a bind failure leaks zero resources.
        let mut tcp_shards = Vec::with_capacity(tcp_shard_count);
        for shard_idx in 0..tcp_shard_count {
            tcp_shards.push(ConnGroupSource::new(
                shard_idx as u32,
                false,
                Arc::clone(&shared_config),
                service.clone(),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&frame_sink),
                Arc::clone(&counters),
                Arc::clone(&barrier),
            ));
        }

        let (listener, tcp_addr) = if let Some(std_listener) = prebound_listener {
            let (src, local_addr) = TcpListenerSource::from_listener(
                std_listener,
                Arc::clone(&shared_config),
                service.clone(),
                Arc::downgrade(lattice),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&frame_sink),
                Arc::clone(&counters),
                Arc::clone(&barrier),
                tcp_shards.clone(),
            )?;
            (Some(src), Some(local_addr))
        } else if let Some(bind_addr) = shared_config.tcp_bind {
            let (src, local_addr) = TcpListenerSource::bind_and_start(
                bind_addr,
                Arc::clone(&shared_config),
                service.clone(),
                Arc::downgrade(lattice),
                Arc::downgrade(io),
                clock.clone(),
                Arc::clone(&frame_sink),
                Arc::clone(&counters),
                Arc::clone(&barrier),
                tcp_shards.clone(),
            )?;
            (Some(src), Some(local_addr))
        } else {
            (None, None)
        };

        #[cfg(feature = "http3")]
        let (quic, udp_addr) = if let Some(bind_addr) = shared_config.udp_bind {
            let (src, local_addr) = QuicEndpointSource::bind_and_start(
                bind_addr,
                Arc::clone(&shared_config),
                service,
                io,
                clock.clone(),
                Arc::clone(&frame_sink),
                Arc::clone(&counters),
                Arc::clone(&barrier),
            )?;
            (Some(src), Some(local_addr))
        } else {
            (None, None)
        };

        #[cfg(not(feature = "http3"))]
        let udp_addr = None;

        // 2. Attach sources to the lattice; on any error, cleanly stop/detach already-attached
        //    sources before returning `Err`.
        lattice
            .add_upstream(notify_sink.delegate())
            .map_err(|err| io::Error::other(format!("attach server notify sink: {err}")))?;

        for (shard_idx, shard) in tcp_shards.iter().enumerate() {
            if let Err(err) = lattice.add_upstream(shard.clone()) {
                for s in &tcp_shards[..shard_idx] {
                    s.post_control(ShardControl::DrainOrStop(StopPolicy::immediate()));
                }
                notify_sink.complete_gracefully();
                return Err(io::Error::other(format!(
                    "attach TCP shard {shard_idx}: {err}"
                )));
            }
        }

        let mut listener_attached = false;
        if let Some(src) = &listener {
            if let Err(err) = lattice.add_upstream(src.clone()) {
                for s in &tcp_shards {
                    s.post_control(ShardControl::DrainOrStop(StopPolicy::immediate()));
                }
                notify_sink.complete_gracefully();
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
            } else {
                for s in &tcp_shards {
                    s.post_control(ShardControl::DrainOrStop(StopPolicy::immediate()));
                }
            }
            notify_sink.complete_gracefully();
            return Err(io::Error::other(format!("attach QUIC endpoint: {err}")));
        }
        #[cfg(not(feature = "http3"))]
        let _ = listener_attached;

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
            listener,
            tcp_shards,
            #[cfg(feature = "http3")]
            quic,
        });

        Ok(HttpServerHandle {
            inner: Arc::new(HandleInner {
                tcp_addr,
                udp_addr,
                counters,
                default_stop_policy,
                barrier,
                control,
            }),
        })
    }
}
