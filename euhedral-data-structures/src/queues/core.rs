//! The chunked ring-buffer queue behind every queue flavour (`BaseConcurrentQueue` upstream).
//!
//! Elements live in power-of-two ring chunks. Counters advance by [`INCREMENT`] per element and wrap
//! onto a chunk through `chunk_mask`. At `epoch`, an unbounded producer that sees no usable slot
//! can publish a `LINK` to the next chunk. The consumer follows that link.
//!
//! Every method is `unsafe` because it relies on a role contract that the handles in `queue.rs`
//! enforce: one single-producer (`sp_*`) caller at a time, one single-consumer (`sc_*`) caller at a time.

#[cfg(test)]
use self::assembly::mp_reserve::Reservation;
use super::chunk::{Chunk, ChunkPool, SlotStorage, TaggedSlot};
use super::consumer_claim::{ConsumerLock, QueueClaim};
use super::core_config::Config;
#[cfg(test)]
use super::queue::Sink;
#[cfg(test)]
use super::queue_utils::{INCREMENT, sp_next_ticket};
use super::role_access::{RoleFlag, RoleFlags};
use super::sp_access::{ChunkEntry, QueueWord};
#[cfg(test)]
use super::vec_prefix::VecPrefixDrain;
use crate::atomics::CachePadded;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};

pub(super) mod assembly;
pub(super) mod consumer_lock;
mod indexing;
pub(super) mod initial_chunk;
#[path = "../../tests/unit/queues/core/linked_handoff.rs"]
mod linked_handoff;
mod mp_reserve;
mod sc_consume;
mod storage;
pub(super) mod trusted_drop;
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
}

impl Drop for ConsumerLock<'_> {
    #[inline]
    fn drop(&mut self) {
        self.release();
    }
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
