//! A [`WorkPool`] that follows the count of a graph's live quanta.

use std::fmt;
use std::mem;
use std::sync::{Arc, OnceLock};

use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::FrameSink;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};

use crate::retire_slot::RetireTarget;
use crate::sync::{AtomicUsize, Ordering};
use crate::work_pool::{Deferrable, WorkPool, WorkSource};

/// Set in the count once the pool refuses new quanta.
const REFUSING: usize = 1 << (usize::BITS - 1);

/// The work pool of a stage graph. `complete` is forced: it refuses every offer at once and strands what is queued.
/// `complete_gracefully` refuses new quanta only; the quanta running go on, their frames are still accepted, and the
/// pool completes when the last of them retires.
pub(crate) struct GraphWorkPool<D, F> {
    pool: WorkPool<D, F>,
    /// The quanta started and not yet retired, with [`REFUSING`] once `complete_gracefully` was called.
    live: AtomicUsize,
    /// Where a frame the completed graph refuses goes, if the user set one.
    dead_letters: OnceLock<DeadLetterHandle>,
}

impl<D: 'static, F: Deferrable> GraphWorkPool<D, F> {
    pub(crate) fn new(pool: WorkPool<D, F>) -> Self {
        Self {
            pool,
            live: AtomicUsize::new(0),
            dead_letters: OnceLock::new(),
        }
    }

    /// Sets the dead-letter handle, once; hands it back if one is set already.
    pub(crate) fn set_dead_letters(
        &self,
        handle: DeadLetterHandle,
    ) -> Result<(), DeadLetterHandle> {
        self.dead_letters.set(handle)
    }

    /// The one rule for a frame the completed graph refuses: a live frame goes to the dead-letter handle when one is
    /// set. Otherwise, or when the handle's own queue has completed (the user closed it before the work it covers),
    /// the frame is leaked: nothing is dropped on this thread.
    pub(crate) fn strand(&self, frame: FrameBox) {
        let frame = match self.dead_letters.get() {
            Some(handle) if frame.is_alive() => {
                match handle.try_send(frame, DeadLetterReason::SourceCompleted) {
                    Ok(()) => return,
                    Err(frame) => frame,
                }
            }
            _ => frame,
        };
        mem::forget(frame);
    }

    /// Counts one more live quantum, unless the pool refuses new ones.
    pub(crate) fn admit(&self) -> bool {
        if self.pool.is_complete() {
            return false;
        }
        let mut count = self.live.load(Ordering::Acquire);
        while count & REFUSING == 0 {
            match self.live.compare_exchange_weak(
                count,
                count + 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return true,
                Err(now) => count = now,
            }
        }
        false
    }

    /// A live quantum retired, or its start was refused after `admit`.
    pub(crate) fn retire(&self) {
        if self.live.fetch_sub(1, Ordering::AcqRel) == REFUSING | 1 {
            self.pool.complete();
        }
    }

    pub(crate) fn live(&self) -> usize {
        self.live.load(Ordering::Acquire) & !REFUSING
    }

    /// Refuses new quanta; completes the pool once none is live.
    pub(crate) fn complete_gracefully(&self) {
        if self.live.fetch_or(REFUSING, Ordering::AcqRel) == 0 {
            self.pool.complete();
        }
    }

    /// Refuses every offer and completes the sources at once.
    pub(crate) fn complete(&self) {
        self.pool.complete();
    }

    pub(crate) fn take_frame(&self, data: D) -> TypedFrame<F> {
        self.pool.take_frame(data)
    }

    pub(crate) fn offer_by_hash(&self, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        self.pool.offer_by_hash(frame)
    }

    pub(crate) fn sources(&self) -> &[Arc<WorkSource<F>>] {
        self.pool.sources()
    }
}

impl<D, F> fmt::Debug for GraphWorkPool<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GraphWorkPool")
            .field("pool", &self.pool)
            .field("live", &(self.live.load(Ordering::Relaxed) & !REFUSING))
            .finish()
    }
}

impl<D: 'static, F: Deferrable> FrameSink for GraphWorkPool<D, F> {
    /// The pool's router: a frame of the pool's type goes to the partition its routing hash picks. A frame the
    /// completed pool refuses is stranded, so this takes any frame of the pool's type.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if let Err(frame) = FrameSink::offer(&self.pool, frame) {
            self.strand(frame);
        }
        Ok(())
    }
}

impl<D: 'static, F: Deferrable> RetireTarget for GraphWorkPool<D, F> {
    /// Offers the frame back to the pool; one it refuses is stranded, never dropped here: without a dead-letter
    /// handle it is let go.
    fn hand_back(&self, frame: FrameBox) {
        let _ = FrameSink::offer(self, frame);
    }
}
