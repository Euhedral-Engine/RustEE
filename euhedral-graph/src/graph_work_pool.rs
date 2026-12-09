//! A [`WorkPool`] that tracks a live unit count for graceful drain and dead-letter stranding.

use std::fmt;
use std::mem;
use std::sync::{Arc, OnceLock};

use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::{FrameSink, LatticeSource};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};

use crate::sync::{AtomicUsize, Ordering};
use crate::work_pool::{Deferrable, WorkPool, WorkSource};

/// Set in the count once the pool refuses new admissions.
const REFUSING: usize = 1 << (usize::BITS - 1);
/// Set in the count from a kill until the last admitted unit retires.
const KILLING: usize = 1 << (usize::BITS - 2);
const COUNT: usize = KILLING - 1;

/// A [`WorkPool`] with a live-unit counter, graceful vs. forced completion, and a dead-letter
/// stranding rule for frames refused after completion. Thread safe.
///
/// [`complete`](Self::complete) is forced: it refuses every offer at once and drops what is queued.
/// [`complete_gracefully`](Self::complete_gracefully) refuses new [`admit`](Self::admit) calls
/// while already-admitted units keep running and offering frames; the underlying pool completes
/// when the last admitted unit calls [`retire`](Self::retire).
///
/// [`kill`](Self::kill) sets the pool's kill switch and, once the last admitted unit retires, clears it and runs the
/// hook of [`set_on_drained`](Self::set_on_drained); the pool then takes the next session's work.
pub struct TrackedWorkPool<D, F> {
    pool: WorkPool<D, F>,
    /// Live admitted units, with [`REFUSING`] set once `complete_gracefully` was called.
    live: AtomicUsize,
    /// Where an alive frame refused by the completed pool goes, if the caller set one.
    dead_letters: OnceLock<DeadLetterHandle>,
    on_drained: OnceLock<Arc<dyn Fn() + Send + Sync>>,
}

impl<D: 'static, F: Deferrable> TrackedWorkPool<D, F> {
    /// Wraps `pool` with zero live units and no dead-letter handle.
    pub fn new(pool: WorkPool<D, F>) -> Self {
        Self {
            pool,
            live: AtomicUsize::new(0),
            dead_letters: OnceLock::new(),
            on_drained: OnceLock::new(),
        }
    }

    /// Sets once the hook [`kill`](Self::kill) runs when its drain ends; returns `Err(hook)` untouched if one is
    /// already set. Thread safe.
    pub fn set_on_drained(
        &self,
        hook: Arc<dyn Fn() + Send + Sync>,
    ) -> Result<(), Arc<dyn Fn() + Send + Sync>> {
        self.on_drained.set(hook)
    }

    /// Kills the frames of the pool's kill switch and refuses new admissions and offers of frames without a switch of
    /// their own until the drain ends: the last admitted unit retires (at once when none is live). Then the switch is
    /// cleared, the hook runs, and the pool takes new work. Does nothing without a kill switch or during a kill; a pool
    /// that is complete, or completing gracefully, is not reopened. Thread safe.
    pub fn kill(&self) {
        let Some(switch) = self.pool.kill_switch() else {
            return;
        };
        switch.store(true, Ordering::Release);
        let before = self.live.fetch_or(KILLING, Ordering::AcqRel);
        if before & (KILLING | REFUSING) == 0 && before & COUNT == 0 {
            self.drained();
        }
    }

    /// Ends a drain: clears the switch, reopens admissions, then runs the hook.
    fn drained(&self) {
        if let Some(switch) = self.pool.kill_switch() {
            switch.store(false, Ordering::Release);
        }
        self.live.fetch_and(!KILLING, Ordering::AcqRel);
        if let Some(hook) = self.on_drained.get()
            && !self.pool.is_complete()
        {
            hook();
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
        while count & (REFUSING | KILLING) == 0 && count + 1 < KILLING {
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

    /// Retires one admitted unit (or rolls back an `admit` whose work never started). Completes
    /// the underlying pool when the last admitted unit retires after
    /// [`complete_gracefully`](Self::complete_gracefully).
    ///
    /// Panics without mutating the count if called with no matching [`admit`](Self::admit). Thread
    /// safe.
    pub fn retire(&self) {
        let mut current = self.live.load(Ordering::Acquire);
        loop {
            let count = current & COUNT;
            assert!(
                count > 0,
                "TrackedWorkPool::retire called without a matching admit"
            );
            match self.live.compare_exchange_weak(
                current,
                current - 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    if current & REFUSING != 0 && count == 1 {
                        self.pool.complete();
                    } else if current & KILLING != 0 && count == 1 {
                        self.drained();
                    }
                    return;
                }
                Err(now) => current = now,
            }
        }
    }

    /// The number of admitted units not yet retired. Thread safe.
    pub fn live(&self) -> usize {
        self.live.load(Ordering::Acquire) & COUNT
    }

    /// Refuses new [`admit`](Self::admit) calls and completes the underlying pool once
    /// [`live`](Self::live) reaches zero. Idempotent and thread safe.
    pub fn complete_gracefully(&self) {
        if self.live.fetch_or(REFUSING, Ordering::AcqRel) == 0 {
            self.pool.complete();
        }
    }

    /// Refuses every offer and completes all sources at once. Idempotent and thread safe.
    pub fn complete(&self) {
        self.pool.complete();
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
}

impl<D, F> fmt::Debug for TrackedWorkPool<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrackedWorkPool")
            .field("pool", &self.pool)
            .field("live", &(self.live.load(Ordering::Relaxed) & COUNT))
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
                if self.pool.sources()[partition].is_complete() {
                    self.strand(frame.into_box());
                    Ok(())
                } else {
                    Err(frame.into_box())
                }
            }
        }
    }
}
