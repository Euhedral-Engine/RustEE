//! On-demand readout of one TCP connection's kernel state: round-trip times and send queue.
//!
//! The connection's own turn takes the sample, because only that turn owns the socket. A
//! [`ConnInfoHandle`] asks for one and reads the latest result; it never touches the socket and
//! never waits.

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use euhedral_io::{AsTxSock, AsyncIo};

use crate::frame::ShardWake;

const NO_MIN_RTT: u64 = u64::MAX >> 32;

/// One sample of a TCP connection's kernel state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnInfo {
    /// Smoothed round-trip time in microseconds.
    pub rtt_us: u32,
    /// Minimum round-trip time in the kernel's window, in microseconds, if the kernel reports it.
    pub min_rtt_us: Option<u32>,
    /// Bytes in the kernel send queue: written to the socket and not yet acknowledged by the
    /// peer, sent or not.
    pub send_queue_bytes: u32,
    /// Counts samples of this connection, starting at 1; a larger value is a newer sample.
    pub sequence: u64,
}

/// Why [`ConnInfoHandle::request`] could not ask for a sample.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnInfoError {
    /// A client stream whose call has not been placed on a connection yet.
    NotConnected,
}

impl fmt::Display for ConnInfoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotConnected => f.write_str("the call is not on a connection yet"),
        }
    }
}

impl std::error::Error for ConnInfoError {}

/// Shared between one connection's turn (writer) and its handles (readers). The fields are
/// separate atomics, so a reader that overlaps a write may see a mix of two neighboring samples.
pub(crate) struct ConnInfoCell {
    requested: AtomicBool,
    rtt_and_min: AtomicU64,
    send_queue: AtomicU64,
    sequence: AtomicU64,
}

impl ConnInfoCell {
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self {
            requested: AtomicBool::new(false),
            rtt_and_min: AtomicU64::new(0),
            send_queue: AtomicU64::new(0),
            sequence: AtomicU64::new(0),
        })
    }

    /// Called from the connection's own turn only, which owns the socket.
    pub(crate) fn is_requested(&self) -> bool {
        self.requested.load(Ordering::Acquire)
    }

    /// Takes a sample on `socket` if one was asked for.
    pub(crate) fn sample_if_requested(&self, io: &AsyncIo, socket: impl AsTxSock) {
        if !self.requested.swap(false, Ordering::AcqRel) {
            return;
        }
        let Ok(info) = io.tcp_conn_info(socket) else {
            return;
        };
        let min = info.min_rtt_us.map_or(NO_MIN_RTT, u64::from);
        self.rtt_and_min
            .store(u64::from(info.rtt_us) | (min << 32), Ordering::Relaxed);
        self.send_queue
            .store(u64::from(info.send_queue_bytes), Ordering::Relaxed);
        self.sequence.fetch_add(1, Ordering::Release);
    }

    fn latest(&self) -> Option<ConnInfo> {
        let sequence = self.sequence.load(Ordering::Acquire);
        if sequence == 0 {
            return None;
        }
        let packed = self.rtt_and_min.load(Ordering::Relaxed);
        let min = packed >> 32;
        Some(ConnInfo {
            rtt_us: packed as u32,
            min_rtt_us: (min != NO_MIN_RTT).then_some(min as u32),
            send_queue_bytes: self.send_queue.load(Ordering::Relaxed) as u32,
            sequence,
        })
    }
}

/// Where a handle finds its connection: set at once for a server stream, later for a client call.
pub(crate) struct ConnInfoLink {
    cell: OnceLock<Arc<ConnInfoCell>>,
}

impl ConnInfoLink {
    pub(crate) fn bound(cell: Arc<ConnInfoCell>) -> Arc<Self> {
        let link = Self {
            cell: OnceLock::new(),
        };
        let _ = link.cell.set(cell);
        Arc::new(link)
    }

    pub(crate) fn unbound() -> Arc<Self> {
        Arc::new(Self {
            cell: OnceLock::new(),
        })
    }

    /// Binds the first connection the call runs on; a call retried onto another connection keeps
    /// reading the first one (a retry after bytes were committed is refused for streaming bodies).
    pub(crate) fn bind(&self, cell: &Arc<ConnInfoCell>) {
        let _ = self.cell.set(Arc::clone(cell));
    }
}

/// Clonable, thread-safe readout of the connection a stream runs on.
///
/// [`request`](Self::request) asks the connection to take a sample on its next turn;
/// [`latest`](Self::latest) returns the newest sample taken, if any. Sampling reads two kernel
/// counters (`TCP_INFO` and the send-queue ioctl) and exists on Linux and Android. Streams of an
/// HTTP/3 connection have no handle.
#[derive(Clone)]
pub struct ConnInfoHandle {
    link: Arc<ConnInfoLink>,
    wake: Arc<dyn ShardWake>,
}

impl ConnInfoHandle {
    pub(crate) fn new(link: Arc<ConnInfoLink>, wake: Arc<dyn ShardWake>) -> Self {
        Self { link, wake }
    }

    /// Asks the connection for a fresh sample, and wakes it to take one.
    ///
    /// # Errors
    ///
    /// [`ConnInfoError::NotConnected`] for a client call that is not on a connection yet.
    pub fn request(&self) -> Result<(), ConnInfoError> {
        let cell = self.link.cell.get().ok_or(ConnInfoError::NotConnected)?;
        cell.requested.store(true, Ordering::Release);
        self.wake.wake();
        Ok(())
    }

    /// The newest sample, or `None` before the first one (or if the platform has none).
    pub fn latest(&self) -> Option<ConnInfo> {
        self.link.cell.get().and_then(|cell| cell.latest())
    }
}

impl fmt::Debug for ConnInfoHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConnInfoHandle").finish_non_exhaustive()
    }
}
