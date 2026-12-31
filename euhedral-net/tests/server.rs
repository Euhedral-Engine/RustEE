//! Loopback tests grouped by protocol, stream behavior, and server lifecycle.
//! Shared wire clients and fixtures are independent of the test scenarios.

#![cfg(any(target_os = "linux", target_os = "android", windows))]
#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration tests use std::sync channels, Mutex, and loopback blocking client sockets"
)]

#[path = "server/backpressure.rs"]
mod backpressure;
#[path = "server/connection_close.rs"]
mod connection_close;
#[path = "server/h1_wire.rs"]
mod h1_wire;
#[cfg(feature = "http2")]
#[path = "server/h2_wire.rs"]
mod h2_wire;
#[cfg(feature = "http3")]
#[path = "server/h3_wire.rs"]
mod h3_wire;
#[path = "server/handoff.rs"]
mod handoff;
#[path = "server/http1.rs"]
mod http1;
#[cfg(feature = "http2")]
#[path = "server/http2.rs"]
mod http2;
#[cfg(feature = "http3")]
#[path = "server/http3.rs"]
mod http3;
#[path = "server/rig.rs"]
mod rig;
#[path = "server/service.rs"]
mod service;
#[path = "server/shutdown.rs"]
mod shutdown;
#[path = "server/startup.rs"]
mod startup;
#[path = "server/streaming.rs"]
mod streaming;
#[path = "server/support.rs"]
mod support;
#[cfg(feature = "tls")]
#[path = "server/tls.rs"]
mod tls;

#[cfg(feature = "tls")]
#[path = "unit/test_certs.rs"]
mod test_certs;
