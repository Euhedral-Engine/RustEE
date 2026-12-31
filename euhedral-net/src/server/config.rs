//! Server settings and startup validation.

#[cfg(doc)]
use super::EuhedralHttpServer;
use super::StopPolicy;
use crate::error::{DefaultErrorReplyFormatter, ErrorReplyFormatter};
use crate::message::HeaderValue;
use crate::proto::h1::{H1Limits, H1LimitsError};
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Config, H2ConfigError};
#[cfg(feature = "http3")]
use crate::proto::h3::{H3Config, H3ConfigError};
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;
use std::{error::Error, fmt, net::SocketAddr, sync::Arc, time::Duration};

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
    /// Default graceful stop policy used by [`super::HttpServerHandle::stop`].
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
