//! A [`WorkPool`] that tracks a live unit count for graceful drain and dead-letter stranding.

use std::fmt;
use std::mem;
use std::sync::{Arc, OnceLock};

use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::FrameSink;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::sync::Callback;

use crate::sync::{AtomicUsize, Ordering};
use crate::work_pool::{Deferrable, WorkPool, WorkSource};

/// Set in the count once the pool refuses new admissions.
const REFUSING: usize = 1 << (usize::BITS - 1);

/// A [`WorkPool`] with a live-unit counter, graceful vs. forced completion, and a dead-letter
/// stranding rule for frames refused after completion. Thread safe.
///
/// [`complete`](Self::complete) is forced: it refuses every offer at once and drops what is queued.
/// [`complete_gracefully`](Self::complete_gracefully) refuses new [`admit`](Self::admit) calls
/// while already-admitted units keep running and offering frames; once [`live`](Self::live)
/// reaches zero, the underlying pool closes gracefully so queued and deferred frames are served
/// until each partition is empty and [`on_complete`](Self::on_complete) fires only then.
pub struct TrackedWorkPool<D, F> {
    pool: WorkPool<D, F>,
    /// Live admitted units, with [`REFUSING`] set once `complete_gracefully` was called.
    live: AtomicUsize,
    /// Where an alive frame refused by the completed pool goes, if the caller set one.
    dead_letters: OnceLock<DeadLetterHandle>,
}

impl<D: 'static, F: Deferrable> TrackedWorkPool<D, F> {
    /// Wraps `pool` with zero live units and no dead-letter handle.
    pub fn new(pool: WorkPool<D, F>) -> Self {
        Self {
            pool,
            live: AtomicUsize::new(0),
            dead_letters: OnceLock::new(),
        }
    }

    /// Sets the dead-letter handle once; returns `Err(handle)` untouched if one is already set.
    /// Thread safe.
    pub fn set_dead_letters(&self, handle: DeadLetterHandle) -> Result<(), DeadLetterHandle> {
        self.dead_letters.set(handle)
    }

    /// Handles a frame refused by the completed pool: an alive frame goes to the dead-letter
    /// handle with [`DeadLetterReason::SourceCompleted`] when one is set; otherwise, or when the
    /// handle's queue is already complete, the frame is leaked (`mem::forget`) so nothing drops or
    /// runs on the calling thread. Thread safe.
    pub fn strand(&self, frame: FrameBox) {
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

    /// Admits one live unit unless the pool is complete or refusing new admissions. Thread safe.
    pub fn admit(&self) -> bool {
        if self.pool.is_complete() {
            return false;
        }
        let mut count = self.live.load(Ordering::Acquire);
        while count & REFUSING == 0 && count + 1 < REFUSING {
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

    /// Retires one admitted unit (or rolls back an `admit` whose work never started) and returns
    /// `true`. Starts the underlying pool's graceful close when the last admitted unit retires
    /// after [`complete_gracefully`](Self::complete_gracefully), so queued and deferred frames are
    /// served until empty before [`on_complete`](Self::on_complete) fires.
    ///
    /// Returns `false` and changes nothing (no count moves, no completion fires) when no admitted
    /// unit is live. While other units are live it cannot tell an unmatched call from a matched
    /// one: it retires one of them. Thread safe.
    #[must_use]
    pub fn retire(&self) -> bool {
        let mut current = self.live.load(Ordering::Acquire);
        loop {
            if current & !REFUSING == 0 {
                return false;
            }
            match self.live.compare_exchange_weak(
                current,
                current - 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    if current == REFUSING | 1 {
                        self.pool.complete_gracefully();
                    }
                    return true;
                }
                Err(now) => current = now,
            }
        }
    }

    /// The number of admitted units not yet retired. Thread safe.
    pub fn live(&self) -> usize {
        self.live.load(Ordering::Acquire) & !REFUSING
    }

    /// Refuses new [`admit`](Self::admit) calls and starts the underlying pool's graceful close
    /// once [`live`](Self::live) reaches zero, so queued and deferred frames are served until
    /// empty before [`on_complete`](Self::on_complete) fires. Idempotent and thread safe.
    pub fn complete_gracefully(&self) {
        if self.live.fetch_or(REFUSING, Ordering::AcqRel) == 0 {
            self.pool.complete_gracefully();
        }
    }

    /// Kills the frames of the pool's kill switch; see [`WorkPool::kill`]. Thread safe.
    pub fn kill(&self) {
        self.pool.kill();
    }

    /// Clears only the pool's kill switch; see [`WorkPool::reset_kill_switch`]. Thread safe.
    pub fn reset_kill_switch(&self) {
        self.pool.reset_kill_switch();
    }

    /// Refuses every offer and completes all sources at once. Idempotent and thread safe.
    pub fn complete(&self) {
        self.pool.complete();
    }

    /// See [`WorkPool::on_complete`]. Thread safe.
    pub fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.pool.on_complete(callback)
    }

    /// Whether the underlying pool is complete. Thread safe.
    pub fn is_complete(&self) -> bool {
        self.pool.is_complete()
    }

    /// Takes a pooled frame holding `data` from the underlying pool. Thread safe.
    pub fn take_frame(&self, data: D) -> TypedFrame<F> {
        self.pool.take_frame(data)
    }

    /// Queues `frame` on `partition`. Hands it back untouched when the pool is complete,
    /// `partition` does not exist, or `frame` waits on a timeline the pool does not have. Thread
    /// safe.
    pub fn offer(&self, partition: usize, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        self.pool.offer(partition, frame)
    }

    /// Queues `frame` on the partition its routing hash picks. Hands it back untouched as
    /// [`offer`](Self::offer) does. Thread safe.
    pub fn offer_by_hash(&self, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        self.pool.offer_by_hash(frame)
    }

    /// The source of each partition, in partition order.
    pub fn sources(&self) -> &[Arc<WorkSource<F>>] {
        self.pool.sources()
    }

    /// The underlying [`WorkPool`]. Thread safe.
    pub fn pool(&self) -> &WorkPool<D, F> {
        &self.pool
    }
}

impl<D, F> fmt::Debug for TrackedWorkPool<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrackedWorkPool")
            .field("pool", &self.pool)
            .field("live", &(self.live.load(Ordering::Relaxed) & !REFUSING))
            .finish()
    }
}

impl<D: 'static, F: Deferrable> FrameSink for TrackedWorkPool<D, F> {
    /// Routes a frame of the pool's type by its routing hash. A frame of another type, or a frame
    /// refused by an open target partition (for example, an out-of-range timeline), is returned
    /// untouched in `Err(frame)`. A frame refused because its target partition is complete is
    /// stranded via [`strand`](Self::strand) and returns `Ok(())`.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let frame = frame.downcast::<F>()?;
        let partition = self.pool.partition_for_hash(frame.header().routing_hash());
        match self.pool.offer(partition, frame) {
            Ok(()) => Ok(()),
            Err(frame) => {
                if self.pool.sources()[partition].is_admission_closed() {
                    self.strand(frame.into_box());
                    Ok(())
                } else {
                    Err(frame.into_box())
                }
            }
        }
    }
}
