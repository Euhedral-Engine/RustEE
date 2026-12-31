use std::fmt;
use std::net::{TcpListener, UdpSocket};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use euhedral_core::generics::{LatticeSource, SourceCell};

use super::{StopBarrier, manual::ServerDriver};

#[cfg(feature = "http3")]
pub(super) type BoundUdp = (UdpSocket, euhedral_io::UdpCapabilities);

#[derive(Default)]
pub(super) struct SocketHandoff {
    pub(super) tcp: SourceCell<Option<TcpListener>>,
    pub(super) driver: SourceCell<Option<Arc<ServerDriver>>>,
    #[cfg(feature = "http3")]
    pub(super) udp: SourceCell<Option<BoundUdp>>,
}

/// A single-use completion for sockets reclaimed by an HTTP server detach.
pub struct HttpServerDetach {
    pub(super) barrier: Arc<StopBarrier>,
    pub(super) sockets: Arc<SocketHandoff>,
    pub(super) dedicated: bool,
}

impl fmt::Debug for HttpServerDetach {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerDetach").finish_non_exhaustive()
    }
}

impl HttpServerDetach {
    /// Reports whether forced shutdown interrupted the detach.
    pub fn is_failed(&self) -> bool {
        self.barrier.forced_closed.load(Ordering::Acquire)
    }

    /// Takes the reclaimed sockets once the former server has drained and stopped driving them.
    pub fn try_take(&mut self) -> Option<HttpServerSockets> {
        if self.is_failed()
            || !self.barrier.is_complete()
            || (self.dedicated && !self.barrier.driver_retired.load(Ordering::Acquire))
        {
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
