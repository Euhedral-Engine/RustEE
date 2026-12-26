//! The chunked ring-buffer queue behind every queue flavour (`BaseConcurrentQueue` upstream).
//!
//! Elements live in power-of-two ring chunks. Counters advance by [`INCREMENT`] per element and wrap
//! onto a chunk through `chunk_mask`. At `epoch`, an unbounded producer that sees no usable slot
//! can publish a `LINK` to the next chunk. The consumer follows that link.
//!
//! Every method is `unsafe` because it relies on a role contract that the handles in `queue.rs`
//! enforce: one single-producer (`sp_*`) caller at a time, one single-consumer (`sc_*`) caller at a time.

use super::chunk::{Chunk, ChunkPool, SlotStorage, TaggedSlot};
use super::consumer_claim::{ConsumerLock, QueueClaim};
use super::core_config::Config;
#[cfg(test)]
use super::queue::Sink;
#[cfg(test)]
use super::queue_utils::sp_next_ticket;
use super::queue_utils::{INCREMENT, mp_fill_count, mp_fill_wanted, mp_used};
use super::role_access::{RoleFlag, RoleFlags};
use super::sp_access::{ChunkEntry, QueueWord};
use super::vec_prefix::VecPrefixDrain;
use crate::atomics::CachePadded;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};

pub(super) mod assembly;
mod indexing;
pub(super) mod initial_chunk;
#[path = "../../tests/unit/queues/core/linked_handoff.rs"]
mod linked_handoff;
mod storage;
mod trusted_drop;
pub(crate) use assembly::Core;
pub(super) use storage::{ConsumerState, ProducerState};

const _: () = {
    assert!(size_of::<RoleFlag>() == size_of::<AtomicBool>());
    assert!(align_of::<RoleFlag>() == align_of::<AtomicBool>());
    assert!(size_of::<RoleFlags>() == size_of::<[AtomicBool; 2]>());
    assert!(align_of::<RoleFlags>() == align_of::<AtomicBool>());
    assert!(size_of::<ChunkEntry>() == size_of::<AtomicBool>());
    assert!(align_of::<ChunkEntry>() == align_of::<AtomicBool>());
    assert!(size_of::<QueueWord>() == size_of::<AtomicI64>());
    assert!(align_of::<QueueWord>() == align_of::<AtomicI64>());
};

unsafe impl<T: Send, S: SlotStorage<T>> Send for Core<T, S> {}
unsafe impl<T: Send, S: SlotStorage<T>> Sync for Core<T, S> {}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(crate) fn pooled_chunks(&self) -> usize {
        self.shared.pool.len()
    }

    pub(crate) fn chunks_allocated(&self) -> usize {
        self.shared.chunks_allocated.load(Ordering::Relaxed)
    }

    #[inline]
    pub(crate) fn max_consume_batch(&self) -> u64 {
        self.config.max_consume_batch()
    }

    /// Sets the batch cap while the queue is still unshared.
    pub(crate) fn set_max_consume_batch(&mut self, batch: u64) {
        self.config.set_max_consume_batch(batch);
    }

    // ----- Consumer lock (multiple consumers) -----

    /// Becomes the active consumer unless another one is, without waiting.
    #[inline]
    pub(crate) fn try_lock_consumers(&self) -> Option<ConsumerLock<'_>> {
        self.mc_lock.try_lock()
    }

    /// Runs the operation while the consumer guard is live, including during unwinding.
    #[inline(always)]
    pub(crate) fn with_consumer_lock<R>(&self, unavailable: R, use_lock: impl FnOnce() -> R) -> R {
        let Some(_lock) = self.try_lock_consumers() else {
            return unavailable;
        };
        use_lock()
    }

    // ----- Multiple producers -----

    /// Appends `item`, or returns it when a bounded queue has no visible space.
    ///
    /// # Safety
    ///
    /// The `mp_*` methods may run on any number of threads at once, but never on a queue that is also
    /// used through the `sp_*` methods.
    #[inline]
    pub(crate) unsafe fn mp_offer(&self, item: T) -> Result<(), T> {
        match unsafe { self.mp_reserve::<true>(INCREMENT) } {
            Reservation::Reserved { chunk, tail, .. } => unsafe {
                self.mp_publish_offer(chunk, tail, item)
            },
            Reservation::Full => Err(item),
        }
    }

    /// Moves the available prefix and leaves any unaccepted suffix in order.
    ///
    /// # Safety
    ///
    /// As for [`mp_offer`](Self::mp_offer).
    #[inline]
    pub(crate) unsafe fn mp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            return 0;
        }
        let mut drain = VecPrefixDrain::new(items);
        while drain.remaining() > 0 {
            let wanted = mp_fill_wanted(drain.remaining());
            match unsafe { self.mp_reserve::<false>(wanted) } {
                Reservation::Full => break,
                Reservation::Reserved { chunk, tail, count } => {
                    let count = mp_fill_count(count);
                    // Write through the chunk the reservation came from, not whatever the tail chunk
                    // is by now: another producer may already have moved on to a newer one.
                    // SAFETY: The reservation is no larger than the remaining input.
                    unsafe {
                        self.mp_publish_batch(chunk, tail, &mut drain, count);
                    }
                }
            }
        }
        let taken = drain.taken();
        drain.close();
        taken
    }

    /// Claims between one slot and `wanted` counter units of room at the tail, never more than the
    /// current epoch allows. An unbounded producer that sees no room can start a new chunk
    /// and claim its first slot.
    #[inline]
    unsafe fn mp_reserve<const SINGLE: bool>(&self, wanted: i64) -> Reservation<T, S> {
        loop {
            let Some((tail, epoch, chunk)) = self.mp_sample() else {
                // Another producer is installing a chunk and will clear the flag in a moment.
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                std::hint::spin_loop();
                continue;
            };
            // The CAS below checks that the sampled ticket still owns the chunk.
            let mut limit = epoch;
            // Each published tail carries the epoch that authorized it.
            if epoch == tail {
                let head = self.consumer.head.mp_observe();
                let used = mp_used(tail, head);
                if used >= self.config.window() as u64 {
                    let Some(growing) = self.growing() else {
                        if !self.tail.mp_bounded_full(used, self.config.window()) {
                            // Another producer advanced tail before the consumer passed this sample.
                            continue;
                        }
                        return Reservation::Full;
                    };
                    if growing.core().tail.mp_freeze(tail).is_ok() {
                        let chunk = unsafe { growing.mp_resize(chunk, tail) };
                        return Reservation::Reserved {
                            chunk,
                            tail,
                            count: INCREMENT,
                        };
                    }
                    continue;
                }
                let (next_epoch, refresh) =
                    self.producer
                        .epoch
                        .mp_renew_epoch(epoch, head, self.config.window());
                if refresh.is_err() {
                    continue;
                }
                limit = next_epoch;
            }

            if let Some((chunk, tail, count)) =
                self.mp_try_claim::<SINGLE>(tail, limit, chunk, wanted)
            {
                return Reservation::Reserved { chunk, tail, count };
            }
        }
    }
}

impl Drop for ConsumerLock<'_> {
    #[inline]
    fn drop(&mut self) {
        self.release();
    }
}

/// What a producer got from [`Core::mp_reserve`].
enum Reservation<T, S: SlotStorage<T>> {
    /// `count` counter units starting at `tail`, all in `chunk`.
    Reserved {
        chunk: *mut Chunk<T, S>,
        tail: i64,
        count: i64,
    },
    /// The producer observed no room in a bounded queue.
    Full,
}

impl<T, S: SlotStorage<T>> Drop for Core<T, S> {
    fn drop(&mut self) {
        Self::retire_arc_adoption(self);
        // The chain starts at the head chunk. Each chunk contains its own destructor panics.
        // SAFETY: this is the last queue owner and teardown holds exclusive access.
        let mut chunk = unsafe { self.consumer.read_chunk() };
        while !chunk.is_null() {
            // SAFETY: Every allocation in the remaining chain belongs to this exclusive destructor.
            let (_boxed, next) = unsafe { super::chunk::raw_owner::reclaim_chunk(chunk) };
            chunk = next;
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/queues/core.rs"]
mod tests;
