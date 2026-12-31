use std::fmt;
use std::net::TcpListener;
#[cfg(any(unix, feature = "http3"))]
use std::net::UdpSocket;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use euhedral_core::generics::{LatticeSource, SourceCell};

use super::{StopBarrier, manual::ServerDriver};

#[cfg(feature = "http3")]
pub(super) type BoundUdp = (UdpSocket, euhedral_io::UdpCapabilities);

#[derive(Default)]
pub(super) struct SocketHandoff {
    tcp: SourceCell<Option<TcpListener>>,
    tcp_reclaimed: AtomicBool,
    pub(super) driver: SourceCell<Option<Arc<ServerDriver>>>,
    #[cfg(feature = "http3")]
    udp: SourceCell<Option<BoundUdp>>,
    #[cfg(feature = "http3")]
    udp_reclaimed: AtomicBool,
}

impl SocketHandoff {
    pub(super) fn save_tcp(&self, listener: TcpListener) {
        *self.tcp.enter() = Some(listener);
        self.tcp_reclaimed.store(true, Ordering::Release);
    }

    #[cfg(feature = "http3")]
    pub(super) fn save_udp(&self, socket: BoundUdp) {
        *self.udp.enter() = Some(socket);
        self.udp_reclaimed.store(true, Ordering::Release);
    }

    pub(super) fn discard(&self) {
        self.tcp.enter().take();
        #[cfg(feature = "http3")]
        self.udp.enter().take();
    }

    fn reclaimed(&self, expected_tcp: bool, expected_udp: bool) -> bool {
        #[cfg(feature = "http3")]
        let udp_reclaimed = self.udp_reclaimed.load(Ordering::Acquire);
        #[cfg(not(feature = "http3"))]
        let udp_reclaimed = false;

        self.tcp_reclaimed.load(Ordering::Acquire) == expected_tcp && udp_reclaimed == expected_udp
    }
}

/// A single-use completion for sockets reclaimed by an HTTP server detach.
pub struct HttpServerDetach {
    pub(super) barrier: Arc<StopBarrier>,
    pub(super) sockets: Arc<SocketHandoff>,
    pub(super) dedicated: bool,
    pub(super) expected_tcp: bool,
    pub(super) expected_udp: bool,
}

impl fmt::Debug for HttpServerDetach {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerDetach").finish_non_exhaustive()
    }
}

impl HttpServerDetach {
    /// Reports whether the server closed before all bound sockets could be reclaimed.
    pub fn is_failed(&self) -> bool {
        if !self.barrier.is_complete() {
            return false;
        }
        self.barrier.forced_closed.load(Ordering::Acquire)
            || (self.driver_finished()
                && !self.sockets.reclaimed(self.expected_tcp, self.expected_udp))
    }

    fn driver_finished(&self) -> bool {
        !self.dedicated || self.barrier.driver_retired.load(Ordering::Acquire)
    }

    /// Takes the reclaimed sockets once the former server has drained and stopped driving them.
    pub fn try_take(&mut self) -> Option<HttpServerSockets> {
        if !self.barrier.is_complete() || !self.driver_finished() || self.is_failed() {
            return None;
        }
        let tcp = self.sockets.tcp.enter().take();
        #[cfg(feature = "http3")]
        let udp = self.sockets.udp.enter().take();
        #[cfg(feature = "http3")]
        let have_udp = udp.is_some();
        #[cfg(not(feature = "http3"))]
        let have_udp = false;
        if tcp.is_none() && !have_udp {
            return None;
        }
        Some(HttpServerSockets {
            tcp,
            #[cfg(feature = "http3")]
            udp,
            driver: self.sockets.driver.enter().take(),
        })
    }
}

/// Bound HTTP server sockets whose former server has stopped using them.
pub struct HttpServerSockets {
    pub(super) tcp: Option<TcpListener>,
    #[cfg(feature = "http3")]
    pub(super) udp: Option<BoundUdp>,
    pub(super) driver: Option<Arc<ServerDriver>>,
}

impl fmt::Debug for HttpServerSockets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerSockets")
            .field("tcp", &self.tcp)
            .finish_non_exhaustive()
    }
}

impl HttpServerSockets {
    /// Returns the original sockets for use outside this HTTP server.
    #[cfg(unix)]
    pub fn into_std(self) -> (Option<TcpListener>, Option<UdpSocket>) {
        #[cfg(feature = "http3")]
        let udp = self.udp.map(|(socket, _)| socket);
        #[cfg(not(feature = "http3"))]
        let udp = None;
        (self.tcp, udp)
    }
}
