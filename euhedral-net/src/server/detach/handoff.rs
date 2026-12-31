//! Socket slots written only after the owning transport finishes its I/O.

#[cfg(feature = "http3")]
use std::net::UdpSocket;
use std::net::{TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

use euhedral_core::generics::SourceCell;

use super::super::manual::ServerDriver;

#[cfg(feature = "http3")]
pub(in crate::server) type BoundUdp = (UdpSocket, euhedral_io::UdpCapabilities);

const WAITING: u8 = 0;
const TAKEN: u8 = 1;
const DISCARDED: u8 = 2;

#[derive(Default)]
pub(in crate::server) struct SocketHandoff {
    state: AtomicU8,
    pub(super) tcp: SourceCell<Option<TcpListener>>,
    tcp_reclaimed: AtomicBool,
    pub(super) accepted_tcp: SourceCell<Option<TcpStream>>,
    pub(in crate::server) driver: SourceCell<Option<Arc<ServerDriver>>>,
    #[cfg(feature = "http3")]
    pub(super) udp: SourceCell<Option<BoundUdp>>,
    #[cfg(feature = "http3")]
    udp_reclaimed: AtomicBool,
}

impl SocketHandoff {
    pub(in crate::server) fn save_accepted_tcp(&self, client: TcpStream) {
        self.save(&self.accepted_tcp, client);
    }

    pub(in crate::server) fn save_tcp(&self, listener: TcpListener) {
        if self.save(&self.tcp, listener) {
            self.tcp_reclaimed.store(true, Ordering::Release);
        }
    }

    #[cfg(feature = "http3")]
    pub(in crate::server) fn save_udp(&self, socket: BoundUdp) {
        if self.save(&self.udp, socket) {
            self.udp_reclaimed.store(true, Ordering::Release);
        }
    }

    fn save<T>(&self, slot: &SourceCell<Option<T>>, value: T) -> bool {
        let Some(mut claimed) = slot.try_enter() else {
            // Only hard discard can claim a slot before its transport publishes it.
            return false;
        };
        if self.state.load(Ordering::SeqCst) == DISCARDED {
            return false;
        }
        *claimed = Some(value);
        claimed.release_seq_cst();
        if self.state.load(Ordering::SeqCst) == DISCARDED {
            Self::discard_slot(slot);
            return false;
        }
        true
    }

    pub(super) fn claim_sockets(&self) -> bool {
        self.state
            .compare_exchange(WAITING, TAKEN, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    pub(in crate::server) fn discard(&self) {
        if self
            .state
            .compare_exchange(WAITING, DISCARDED, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            return;
        }
        Self::discard_slot(&self.tcp);
        Self::discard_slot(&self.accepted_tcp);
        #[cfg(feature = "http3")]
        Self::discard_slot(&self.udp);
    }

    fn discard_slot<T>(slot: &SourceCell<Option<T>>) {
        if let Some(mut value) = slot.try_enter() {
            value.take();
        }
    }

    pub(super) fn reclaimed(&self, expected_tcp: bool, expected_udp: bool) -> bool {
        #[cfg(feature = "http3")]
        let udp_reclaimed = self.udp_reclaimed.load(Ordering::Acquire);
        #[cfg(not(feature = "http3"))]
        let udp_reclaimed = false;

        self.tcp_reclaimed.load(Ordering::Acquire) == expected_tcp && udp_reclaimed == expected_udp
    }
}
