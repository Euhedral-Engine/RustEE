//! Retirement continuation frame, refusal error, and opaque parcel.

use std::fmt;
use std::sync::{Arc, Weak};

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_graph::RetireSlot;

use crate::{GpuError, POISONED_STATUS, RetireTicket, Stream};

use super::pool::RetirePool;

/// Stream and state returned untouched when [`retire_into`](super::retire_into) or
/// [`retire_into_with`](super::retire_into_with) refuses or fails to arm a retirement.
#[derive(Debug)]
pub struct RetireError<S, T = ()> {
    pub stream: S,
    pub state: T,
    pub error: GpuError,
}

pub(crate) type Then<S, T> = Box<dyn FnOnce(S, T, RetireTicket, &Arc<RetirePool<S, T>>) + Send>;

/// Payload carried by a [`Continuation`]: the owned stream, caller state, and callback closure.
pub struct Parcel<S: Stream, T: Send + 'static> {
    pub(crate) stream: S,
    pub(crate) state: T,
    pub(crate) then: Then<S, T>,
    pub(crate) seq: u64,
    pub(crate) slot: Arc<RetireSlot>,
    pub(crate) pool: Weak<RetirePool<S, T>>,
    pub(crate) dead_letters: Option<DeadLetterHandle>,
}

impl<S: Stream, T: Send + 'static> fmt::Debug for Parcel<S, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Parcel")
            .field("seq", &self.seq)
            .finish_non_exhaustive()
    }
}

/// Lattice frame running a retirement continuation on a worker once the device callback fires or
/// the lane pool is declared dead.
///
/// Single-owner (`Send`, not `Sync`). If the frame never runs (because its [`RetirePool`] completed
/// or dropped), dropping it forwards the continuation to its [`DeadLetterHandle`] when configured;
/// a dead-letter handler may downcast and call [`take`](Self::take) to recover `(S, T)`.
pub struct Continuation<S: Stream, T: Send + 'static> {
    parcel: Option<Parcel<S, T>>,
    /// Set by [`RetirePool::complete`] when abandoning an unrun continuation.
    stranded: bool,
}

impl<S: Stream, T: Send + 'static> Continuation<S, T> {
    /// An unordered frame whose routing hash is mixed with `seed`, so continuations of one pool
    /// spread across workers.
    pub(crate) fn frame(seed: u64, parcel: Parcel<S, T>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0);
        header.randomize_hash(seed);
        TypedFrame::new(
            header,
            Self {
                parcel: Some(parcel),
                stranded: false,
            },
        )
    }

    pub(crate) fn mark_stranded(&mut self) {
        self.stranded = true;
    }

    /// Removes and returns `(stream, state)` from an unrun continuation, leaving it empty.
    ///
    /// Intended for a dead-letter handler so it can hand the stream back to its owner rather than
    /// dropping it on a lattice worker. Returns `None` if already emptied.
    pub fn take(&mut self) -> Option<(S, T)> {
        let parcel = self.parcel.take()?;
        Some((parcel.stream, parcel.state))
    }
}

impl<S: Stream, T: Send + 'static> fmt::Debug for Continuation<S, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Continuation")
            .field("pending", &self.parcel.is_some())
            .finish()
    }
}

impl<S: Stream, T: Send + 'static> Frame for Continuation<S, T> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(pool) = self
            .parcel
            .as_ref()
            .and_then(|parcel| parcel.pool.upgrade())
        else {
            return Ok(());
        };
        let Some(parcel) = self.parcel.take() else {
            return Ok(());
        };
        let status = parcel.slot.status().unwrap_or(POISONED_STATUS);
        let ticket =
            RetireTicket::new(parcel.stream.id(), parcel.stream.lane(), parcel.seq, status);
        (parcel.then)(parcel.stream, parcel.state, ticket, &pool);
        Ok(())
    }
}

impl<S: Stream, T: Send + 'static> Drop for Continuation<S, T> {
    fn drop(&mut self) {
        let Some(mut parcel) = self.parcel.take() else {
            return;
        };
        let Some(handle) = parcel.dead_letters.take() else {
            // If abandoned by the pool before its retirement arrived, dropping the stream could
            // block on unfinished device work, so leak the parcel rather than drop it.
            if self.stranded && !parcel.slot.arrived() {
                std::mem::forget(parcel);
            }
            return;
        };
        let letter = Self::frame(0, parcel);
        if let Err(letter) = handle.try_send(letter.into_box(), DeadLetterReason::SourceCompleted) {
            std::mem::forget(letter);
        }
    }
}
