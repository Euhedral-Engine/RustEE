//! Owns the public lifecycle handle and its shutdown registrations.

#[cfg(doc)]
use super::EuhedralHttpServer;
use super::control::ServerControl;
use super::{HttpServerCounters, HttpServerDetach, SocketHandoff, StopBarrier, StopPolicy};
#[cfg(feature = "tls")]
use crate::tls::TlsServerConfig;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::LatticeSource;
use euhedral_graph::clock::Clock;
use std::sync::Arc;
use std::{fmt, io, net::SocketAddr, time::Duration};

pub(super) struct HandleInner {
    pub(super) tcp_addr: Option<SocketAddr>,
    pub(super) udp_addr: Option<SocketAddr>,
    pub(super) clock: Clock,
    pub(super) counters: Arc<HttpServerCounters>,
    pub(super) default_stop_policy: StopPolicy,
    pub(super) barrier: Arc<StopBarrier>,
    pub(super) control: Box<dyn ServerControl>,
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
    pub(super) inner: Arc<HandleInner>,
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
        } else if !self.inner.barrier.is_hard_closed() && policy.drain_limit == Some(Duration::ZERO)
        {
            self.inner.control.escalate_now();
        }
    }

    /// Stops the server under `policy` and reserves the bound sockets for reuse.
    ///
    /// A TCP accept that completes during detach transfers its unread client
    /// with the listener, even for an immediate policy. The policy applies to
    /// connections already admitted by the listener.
    ///
    /// An admitted TCP client can start its first request within the original
    /// drain limit. Activity does not extend the deadline. An immediate detach
    /// allows no wait. Live streams stay on this server.
    ///
    /// May be called once across all handle clones. A preceding stop or detach is refused.
    /// Keep the lattice running until the detach completion returns its sockets or reports failure.
    /// On Windows, use a server started with dedicated I/O through the manual API.
    pub fn detach(&self, policy: StopPolicy) -> io::Result<HttpServerDetach> {
        self.check_detach()?;
        self.start_detach(policy)
    }

    /// Starts [`detach`](Self::detach) only when no TCP or QUIC connection is open
    /// or being admitted. A busy server returns [`io::ErrorKind::WouldBlock`]
    /// without stopping intake. The caller may retry after the clients leave.
    /// A quiet bidirectional stream keeps its connection open. QUIC admission
    /// begins at Connected or the first early request, whichever arrives first.
    /// A partial handshake alone does not prevent detach.
    pub fn try_detach(&self, policy: StopPolicy) -> io::Result<HttpServerDetach> {
        self.check_detach()?;
        if self.inner.barrier.stop_started() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "HTTP server shutdown has started",
            ));
        }
        self.inner.counters.close_idle_admissions()?;
        // Only a competing shutdown can now win the server's stop transition.
        self.start_detach(policy)
    }

    fn check_detach(&self) -> io::Result<()> {
        if self.inner.barrier.is_complete() {
            return Err(io::Error::new(
                io::ErrorKind::NotConnected,
                "the HTTP server has closed",
            ));
        }
        #[cfg(windows)]
        if !self.inner.barrier.is_dedicated() {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "Windows HTTP detach requires a server started with dedicated I/O",
            ));
        }
        Ok(())
    }

    fn start_detach(&self, policy: StopPolicy) -> io::Result<HttpServerDetach> {
        let sockets = Arc::new(SocketHandoff::default());
        if !self
            .inner
            .barrier
            .begin_detach(&sockets, policy, self.inner.clock.now())
        {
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
