//! On-demand readout of one TCP connection's kernel state: round-trip times and send queue.
//!
//! The connection's own turn takes the sample, because only that turn owns the socket. A
//! [`ConnInfoHandle`] asks for one and reads the latest result; it never touches the socket and
//! never waits.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use euhedral_io::{AsTxSock, AsyncIo};

use crate::frame::ShardWake;

const NONE_U32: u64 = u32::MAX as u64;

/// One sample of a TCP connection's kernel state.
///
/// Fields of one sample may come from two neighboring samples when [`ConnInfoHandle::latest`]
/// overlaps a new one being taken; [`sequence`](Self::sequence) is the newest of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnInfo {
    /// Smoothed round-trip time in microseconds.
    pub rtt_us: u32,
    /// Minimum round-trip time in the kernel's window, in microseconds, if the kernel reports it.
    pub min_rtt_us: Option<u32>,
    /// Bytes written to the socket that the kernel has not sent yet, if the kernel reports it.
    pub unsent_bytes: Option<u32>,
    /// Bytes written to the socket and not yet acknowledged by the peer: the unsent bytes plus
    /// those sent and still in flight.
    pub queued_bytes: u32,
    /// Counts samples of this call or connection, starting at 1; a larger value is a newer one.
    pub sequence: u64,
}

/// Why [`ConnInfoHandle::request`] could not ask for a sample.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnInfoError {
    /// A client stream whose call is not on a connection (not placed on one yet).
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

/// Where samples are published and asked for. A server connection has one for all its streams;
/// a client call has its own, which whichever connection currently runs the call fills in.
pub(crate) struct ConnInfoCell {
    requested: AtomicBool,
    rtt_and_min: AtomicU64,
    queued_and_unsent: AtomicU64,
    sequence: AtomicU64,
}

impl ConnInfoCell {
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self {
            requested: AtomicBool::new(false),
            rtt_and_min: AtomicU64::new(0),
            queued_and_unsent: AtomicU64::new(0),
            sequence: AtomicU64::new(0),
        })
    }

    pub(crate) fn is_requested(&self) -> bool {
        self.requested.load(Ordering::Acquire)
    }

    /// Takes a sample on `socket` if one was asked for. Called from the turn that owns the socket.
    pub(crate) fn sample_if_requested(&self, io: &AsyncIo, socket: impl AsTxSock) {
        if !self.requested.swap(false, Ordering::AcqRel) {
            return;
        }
        let Ok(info) = io.tcp_conn_info(socket) else {
            return;
        };
        let min = info.min_rtt_us.map_or(NONE_U32, u64::from);
        self.rtt_and_min
            .store(u64::from(info.rtt_us) | (min << 32), Ordering::Relaxed);
        let unsent = info.unsent_bytes.map_or(NONE_U32, u64::from);
        self.queued_and_unsent.store(
            u64::from(info.queued_bytes) | (unsent << 32),
            Ordering::Relaxed,
        );
        self.sequence.fetch_add(1, Ordering::Release);
    }

    fn latest(&self) -> Option<ConnInfo> {
        let sequence = self.sequence.load(Ordering::Acquire);
        if sequence == 0 {
            return None;
        }
        let rtt_and_min = self.rtt_and_min.load(Ordering::Relaxed);
        let min = rtt_and_min >> 32;
        let queued_and_unsent = self.queued_and_unsent.load(Ordering::Relaxed);
        let unsent = queued_and_unsent >> 32;
        Some(ConnInfo {
            rtt_us: rtt_and_min as u32,
            min_rtt_us: (min != NONE_U32).then_some(min as u32),
            unsent_bytes: (unsent != NONE_U32).then_some(unsent as u32),
            queued_bytes: queued_and_unsent as u32,
            sequence,
        })
    }
}

/// Where a handle finds the cell its stream's samples go to, and whether a connection runs it.
pub(crate) struct ConnInfoLink {
    cell: Arc<ConnInfoCell>,
    connected: AtomicBool,
}

impl ConnInfoLink {
    /// A server stream's link: its connection's cell, connected for as long as the stream lives.
    pub(crate) fn bound(cell: Arc<ConnInfoCell>) -> Arc<Self> {
        Arc::new(Self {
            cell,
            connected: AtomicBool::new(true),
        })
    }

    /// A client call's link: its own cell, connected once a connection takes the call.
    pub(crate) fn for_call() -> Arc<Self> {
        Arc::new(Self {
            cell: ConnInfoCell::new(),
            connected: AtomicBool::new(false),
        })
    }

    /// Marks the call as running on a connection. Called again by each connection a retried or
    /// redirected call is placed on, which then fills in the same cell.
    pub(crate) fn place(&self) {
        self.connected.store(true, Ordering::Release);
    }

    pub(crate) fn cell(&self) -> &ConnInfoCell {
        &self.cell
    }
}

/// Clonable, thread-safe readout of the TCP connection a stream runs on.
///
/// [`request`](Self::request) asks the connection to take a sample on its next turn;
/// [`latest`](Self::latest) returns the newest sample taken, if any. It reads the kernel's
/// smoothed and minimum round-trip times and its send-queue bytes, on Linux and Android. A call
/// that is retried or redirected keeps one handle: samples come from the connection it runs on
/// now. Streams of an HTTP/3 connection have no handle.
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
    /// [`ConnInfoError::NotConnected`] for a client call that no connection has taken yet.
    pub fn request(&self) -> Result<(), ConnInfoError> {
        if !self.link.connected.load(Ordering::Acquire) {
            return Err(ConnInfoError::NotConnected);
        }
        self.link.cell.requested.store(true, Ordering::Release);
        self.wake.wake();
        Ok(())
    }

    /// The newest sample, or `None` before the first one (or if the platform has none).
    ///
    /// The fields of the returned sample may come from two neighboring samples when this call
    /// overlaps a new one being taken.
    pub fn latest(&self) -> Option<ConnInfo> {
        self.link.cell.latest()
    }
}

impl fmt::Debug for ConnInfoHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConnInfoHandle").finish_non_exhaustive()
    }
}
