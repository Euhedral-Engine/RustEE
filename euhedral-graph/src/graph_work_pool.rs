//! A [`WorkPool`] that follows the count of a graph's live quanta.

use std::fmt;
use std::mem;
use std::sync::{Arc, OnceLock};

use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::FrameSink;

use crate::retire_slot::RetireTarget;
use crate::sync::{AtomicUsize, Ordering};
use crate::work_pool::{Deferrable, WorkPool, WorkSource};

/// Set in the count once the pool refuses new quanta.
const REFUSING: usize = 1 << (usize::BITS - 1);

/// A quantum's frame that a device retirement could not hand back, because the graph was completed before its callback
/// arrived. It holds the quantum, which cannot retire while it is held. Dropping it ends the quantum as failed (`DeviceFailed` when the frame was the quantum's retirement, `Failed` for a stage's frame), which
/// runs the stages' hooks and may arm a retirement: drop it on a thread that may do that, never on the driver's.
pub struct Stranded {
    _frame: FrameBox,
}

impl fmt::Debug for Stranded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Stranded").finish_non_exhaustive()
    }
}

/// What gets a [`Stranded`] frame. Runs on the thread the device's callback runs on.
pub type StrandedHandler = Box<dyn Fn(Stranded) + Send + Sync>;

/// The work pool of a stage graph. `complete` is forced: it refuses every offer at once and strands what is queued.
/// `complete_gracefully` refuses new quanta only; the quanta running go on, their frames are still accepted, and the
/// pool completes when the last of them retires.
pub(crate) struct GraphWorkPool<D, F> {
    pool: WorkPool<D, F>,
    /// The quanta started and not yet retired, with [`REFUSING`] once `complete_gracefully` was called.
    live: AtomicUsize,
    /// What gets a frame the pool refuses when a retirement hands it back.
    stranded: OnceLock<StrandedHandler>,
}

impl<D: 'static, F: Deferrable> GraphWorkPool<D, F> {
    pub(crate) fn new(pool: WorkPool<D, F>) -> Self {
        Self {
            pool,
            live: AtomicUsize::new(0),
            stranded: OnceLock::new(),
        }
    }

    /// Registers the handler for stranded frames, once; hands it back if one is registered already.
    pub(crate) fn on_stranded(&self, handler: StrandedHandler) -> Result<(), StrandedHandler> {
        self.stranded.set(handler)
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
    /// The pool's router: a frame of the pool's type goes to the partition its routing hash picks.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        FrameSink::offer(&self.pool, frame)
    }
}

impl<D: 'static, F: Deferrable> RetireTarget for GraphWorkPool<D, F> {
    /// Offers the frame back to the pool; one it refuses goes to the registered handler, or is leaked, never dropped
    /// here.
    fn hand_back(&self, frame: FrameBox) {
        let Err(frame) = FrameSink::offer(self, frame) else {
            return;
        };
        match self.stranded.get() {
            Some(handler) => handler(Stranded { _frame: frame }),
            None => mem::forget(frame),
        }
    }
}
