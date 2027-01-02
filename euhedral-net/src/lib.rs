//! Unified HTTP/1.1, HTTP/2, and HTTP/3 transport crate for RustEE.
//!
//! Provides zero-copy non-contiguous message bodies ([`Piece`], [`PieceChain`]), strict sans-IO
//! HTTP/1.1, HTTP/2 (HPACK), and HTTP/3 (QPACK/QUIC) wire engines ([`proto`], [`parse`],
//! [`mod@write`]), TLS 1.2/1.3 with race-free Linux kTLS cutover ([`tls`]), cancellable non-blocking
//! DNS resolution ([`dns`]), and lattice-native multi-protocol server ([`server`]) and streaming
//! client ([`client`]) runtimes over `euhedral-io` (`AsyncIo`) and `euhedral-core`
//! (`ControlPlaneLattice`) with `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

pub mod client;
pub mod conn_info;
pub mod dns;
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub mod error;
pub mod frame;
pub mod message;
pub mod parse;
pub mod piece;
pub mod proto;
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub mod server;
pub mod station;
pub mod stream_state;
pub mod timeouts;
#[cfg(feature = "tls")]
pub mod tls;
pub mod write;

#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub use client::EuhedralHttpClient;
pub use client::{
    AlpnPreference, CallOptions, CallStage, CleanH1Conn, ClientConfig, ClientConfigError,
    ClientCounters, ClientResponseEvent, ClientResponseFrame, ClientResponseHandler,
    ClientResponseSource, ConnectionPool, CredentialStripRule, NetError, NoRetryPolicy, PoolConfig,
    PoolKey, RangeFallbackPolicy, RangeOutcome, RedirectConfig, RedirectSanitizer, RetryContext,
    RetryDecision, RetryPolicy, RetryTrigger,
};
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub use dns::AsyncDnsResolver;
pub use dns::{
    DnsCancelHandle, DnsConfigError, DnsError, DnsResolver, DnsResolverConfig, ResolvConf,
};
pub use error::{
    DefaultErrorReplyFormatter, ErrorReply, ErrorReplyContext, ErrorReplyFormatter, ProtocolError,
    RefuseReason, Refused, ServerErrorOrigin, StreamAbortReason, StreamClientError,
};
pub use frame::{
    CancelHandle, ClientStreamHandle, CommunicationMethod, DetachedResponder, DrainHandle,
    HttpFrame, HttpService, PeerEofHandle, RouteDecision, ServerInbound, ServerResponder,
    ServerStreamSender, StreamSourceHandle, StreamToken,
};
pub use message::{
    Authority, ByteRange, ConnectionMode, ContentRange, HeaderField, HeaderList, HeaderName,
    HeaderValue, Headers, KnownHeader, Method, ParseError, Request, RequestHead, Response,
    ResponseHead, RetryAfter, Scheme, TargetForm, Version, WriteError, reason_phrase,
    status_has_no_body,
};
pub use parse::{Limits, PendingHead, Progress, RequestParser, ResponseParser, State};
pub use piece::{BufferPool, Piece, PieceChain};
#[cfg(any(target_os = "linux", target_os = "android", windows))]
pub use server::{
    EuhedralHttpServer, HttpServerConfig, HttpServerConfigError, HttpServerCounters,
    HttpServerDetach, HttpServerHandle, HttpServerLiveDetach, HttpServerSockets, ManualHttpServer,
    ServerConfig, ServerCounters, ServerHandle, StopPolicy,
};
pub use station::{Drive, Post, ReadyQueue, Station, WeakReadySink};
pub use timeouts::{TimeoutCapacityError, Timeouts, Timer};
#[cfg(feature = "tls")]
pub use tls::{
    AlpnProtocol, ClientTrust, ServerCertSource, TlsClientConfig, TlsClientOptions, TlsOffloadMode,
    TlsServerConfig, TlsServerOptions,
};
pub use write::{
    write_chunk, write_chunked_head, write_continue, write_last_chunk, write_request,
    write_response, write_response_head,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(all(test, feature = "tls"))]
#[path = "../tests/unit/test_certs.rs"]
mod test_certs;
#[cfg(test)]
#[path = "../tests/unit/tests.rs"]
mod tests;
