//! Socket slots written only after the owning transport finishes its I/O.

use std::net::TcpListener;
#[cfg(feature = "http3")]
use std::net::UdpSocket;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use euhedral_core::generics::SourceCell;

use super::super::manual::ServerDriver;

#[cfg(feature = "http3")]
pub(in crate::server) type BoundUdp = (UdpSocket, euhedral_io::UdpCapabilities);

#[derive(Default)]
pub(in crate::server) struct SocketHandoff {
    pub(super) tcp: SourceCell<Option<TcpListener>>,
    tcp_reclaimed: AtomicBool,
    pub(in crate::server) driver: SourceCell<Option<Arc<ServerDriver>>>,
    #[cfg(feature = "http3")]
    pub(super) udp: SourceCell<Option<BoundUdp>>,
    #[cfg(feature = "http3")]
    udp_reclaimed: AtomicBool,
}

impl SocketHandoff {
    pub(in crate::server) fn save_tcp(&self, listener: TcpListener) {
        *self.tcp.enter() = Some(listener);
        self.tcp_reclaimed.store(true, Ordering::Release);
    }

    #[cfg(feature = "http3")]
    pub(in crate::server) fn save_udp(&self, socket: BoundUdp) {
        *self.udp.enter() = Some(socket);
        self.udp_reclaimed.store(true, Ordering::Release);
    }

    pub(in crate::server) fn discard(&self) {
        self.tcp.enter().take();
        #[cfg(feature = "http3")]
        self.udp.enter().take();
    }

    pub(super) fn reclaimed(&self, expected_tcp: bool, expected_udp: bool) -> bool {
        #[cfg(feature = "http3")]
        let udp_reclaimed = self.udp_reclaimed.load(Ordering::Acquire);
        #[cfg(not(feature = "http3"))]
        let udp_reclaimed = false;

        self.tcp_reclaimed.load(Ordering::Acquire) == expected_tcp && udp_reclaimed == expected_udp
    }
}
