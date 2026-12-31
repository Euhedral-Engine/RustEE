//! Caller-selected limits for each shutdown phase.

#[cfg(doc)]
use super::EuhedralHttpServer;
use std::time::Duration;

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
