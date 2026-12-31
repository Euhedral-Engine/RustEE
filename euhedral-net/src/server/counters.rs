//! Telemetry shared by all server transports.

use euhedral_data_structures::atomics::{CachePadded, ClosableCount};
use std::fmt;
use std::io;
use std::sync::atomic::{AtomicU64, Ordering};

/// Lock-free atomic server telemetry counters shared across TCP connections and the QUIC endpoint.
pub struct HttpServerCounters {
    // Only try_detach closes this count. Transport reservations keep it open
    // from the start of admission until the connection releases its slot.
    admissions: ClosableCount,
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
            admissions: ClosableCount::new(),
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

    pub(super) fn close_idle_admissions(&self) -> io::Result<()> {
        if self.admissions.close_if_empty() {
            return Ok(());
        }
        if self.admissions.is_closed() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "HTTP detach has started",
            ));
        }
        Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "HTTP connections are still open",
        ))
    }

    fn reserve_connection(&self) -> bool {
        if self.admissions.enter() {
            return true;
        }
        self.admissions.leave(1);
        false
    }

    #[inline]
    pub(crate) fn try_reserve_tcp_connection(
        &self,
        max_connections: usize,
    ) -> Result<(), io::ErrorKind> {
        if !self.reserve_connection() {
            return Err(io::ErrorKind::NotConnected);
        }
        let cap = max_connections as u64;
        self.active_tcp_connections
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                if cur < cap { Some(cur + 1) } else { None }
            })
            .map(|_| ())
            .map_err(|_| {
                self.admissions.leave(1);
                io::ErrorKind::WouldBlock
            })
    }

    #[inline]
    pub(crate) fn release_tcp_connection(&self) {
        self.active_tcp_connections.fetch_sub(1, Ordering::AcqRel);
        self.admissions.leave(1);
    }

    #[cfg(feature = "http3")]
    #[inline]
    pub(crate) fn try_reserve_quic_connection(&self) -> bool {
        if !self.reserve_connection() {
            return false;
        }
        self.active_quic_connections.fetch_add(1, Ordering::AcqRel);
        true
    }

    #[cfg(feature = "http3")]
    #[inline]
    pub(crate) fn dec_quic_connection(&self) {
        self.active_quic_connections.fetch_sub(1, Ordering::AcqRel);
        self.admissions.leave(1);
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
