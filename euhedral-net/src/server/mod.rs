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

mod barrier;
mod config;
mod conn;
mod control;
mod counters;
mod detach;
mod h1;
#[cfg(feature = "http2")]
mod h2;
mod handle;
mod listener;
mod manual;
#[cfg(feature = "http3")]
mod quic;
mod startup;
mod stop_policy;
#[cfg(test)]
#[path = "../../tests/unit/server_support.rs"]
mod test_support;
mod tls_io;

pub use config::{
    DEFAULT_MAX_H1_PIPELINED_REQUESTS, DEFAULT_MAX_STREAM_TX_BYTES, DEFAULT_OUTBOUND_DRAIN_BATCH,
    DEFAULT_READ_CHUNK, HttpServerConfig, HttpServerConfigError,
};
pub use counters::HttpServerCounters;
pub use detach::{HttpServerDetach, HttpServerSockets};
pub use handle::HttpServerHandle;
pub use manual::{HttpServerLiveDetach, ManualHttpServer};
pub use startup::EuhedralHttpServer;
pub use stop_policy::StopPolicy;

use barrier::StopBarrier;
#[cfg(feature = "http3")]
use detach::BoundUdp;
use detach::SocketHandoff;

/// Type alias for [`HttpServerConfig`].
pub type ServerConfig = HttpServerConfig;

/// Type alias for [`HttpServerHandle`].
pub type ServerHandle = HttpServerHandle;

/// Type alias for [`HttpServerCounters`].
pub type ServerCounters = HttpServerCounters;
