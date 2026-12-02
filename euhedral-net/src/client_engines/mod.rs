//! Sans-IO HTTP client state machines: keep-alive and multiplexed connection pooling ([`pool`]),
//! redirect resolution and credential sanitization ([`redirect`]), caller-supplied retry policy
//! enforcement ([`retry`]), and `Range`/`Content-Range` + body-length accounting ([`range`]).
//!
//! Every engine in this module is pure, deterministic, `#![forbid(unsafe_code)]`, and
//! feature-independent: it performs zero socket I/O, holds zero locks, and drives all expirations
//! from caller-supplied `Instant` values.

pub mod pool;
pub mod range;
pub mod redirect;
pub mod retry;
