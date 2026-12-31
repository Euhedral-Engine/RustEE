//! Single-use completion for reclaiming a stopped server's sockets.

mod handoff;

#[cfg(feature = "http3")]
pub(super) use handoff::BoundUdp;
pub(super) use handoff::SocketHandoff;

use std::fmt;
#[cfg(unix)]
use std::net::UdpSocket;
use std::net::{TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use euhedral_core::generics::LatticeSource;

use super::{StopBarrier, manual::ServerDriver};

/// A single-use completion for sockets reclaimed by an HTTP server detach.
pub struct HttpServerDetach {
    pub(super) barrier: Arc<StopBarrier>,
    pub(super) sockets: Arc<SocketHandoff>,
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
            || (self.barrier.is_retired()
                && !self.sockets.reclaimed(self.expected_tcp, self.expected_udp))
    }

    /// Takes the reclaimed sockets once the former server has drained and stopped driving them.
    pub fn try_take(&mut self) -> Option<HttpServerSockets> {
        if !self.barrier.is_complete()
            || !self.barrier.is_retired()
            || self.is_failed()
            || !self.sockets.claim_sockets()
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
            accepted_tcp: self.sockets.accepted_tcp.enter().take(),
            #[cfg(feature = "http3")]
            udp,
            driver: self.sockets.driver.enter().take(),
        })
    }
}

/// Bound server sockets and any client accepted as the former server detached.
pub struct HttpServerSockets {
    pub(super) tcp: Option<TcpListener>,
    pub(super) accepted_tcp: Option<TcpStream>,
    #[cfg(feature = "http3")]
    pub(super) udp: Option<BoundUdp>,
    pub(super) driver: Option<Arc<ServerDriver>>,
}

impl fmt::Debug for HttpServerSockets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServerSockets")
            .field("tcp", &self.tcp)
            .field("accepted_tcp", &self.accepted_tcp)
            .finish_non_exhaustive()
    }
}

impl HttpServerSockets {
    /// Takes the one client, if any, accepted during detach before HTTP admission.
    ///
    /// Its first bytes remain unread. Leave it here for automatic admission by
    /// [`serve_manual_with_sockets`](super::EuhedralHttpServer::serve_manual_with_sockets).
    pub fn take_accepted_tcp(&mut self) -> Option<TcpStream> {
        self.accepted_tcp.take()
    }

    /// Returns the bound sockets for use outside this HTTP server.
    ///
    /// Call [`take_accepted_tcp`](Self::take_accepted_tcp) first to keep the client.
    /// Consuming the sockets here closes any client still held.
    #[cfg(unix)]
    pub fn into_std(self) -> (Option<TcpListener>, Option<UdpSocket>) {
        #[cfg(feature = "http3")]
        let udp = self.udp.map(|(socket, _)| socket);
        #[cfg(not(feature = "http3"))]
        let udp = None;
        (self.tcp, udp)
    }
}
