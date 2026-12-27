// verus: trusted
//! Minimal trusted unwind guards, destructors, Send/Sync bounds, and unique-owner batch
//! configuration for verified queue operations.

use super::{Core, QueueWord, SlotStorage};
use crate::queues::consumer_claim::ConsumerLock;
use crate::queues::role_access::{RoleFlag, RoleFlags};
use crate::queues::sp_access::ChunkEntry;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicI64};
use vstd::prelude::*;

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

/// Publishes the consumer's head when a single-consumer drain finishes or unwinds.
#[verus_verify]
pub(super) struct HeadCommit<'a> {
    pub(super) cell: &'a QueueWord,
    pub(super) head: i64,
}

verus! {

/// Publishes the consumer's head if a bounded drain unwinds before calling its verified commit path.
pub(in crate::queues) struct BoundedHeadCommit<'a> {
    pub(in crate::queues) cell: &'a QueueWord,
    pub(in crate::queues) head: i64,
}

#[verifier::external_body]
#[inline(always)]
pub(in crate::queues) fn forget_consumer_lock(lock: ConsumerLock<'_>)
    requires !lock.active(),
    opens_invariants none
    no_unwind
{
    std::mem::forget(lock);
}

#[verifier::external_body]
#[inline(always)]
pub(in crate::queues) fn forget_bounded_head_commit(commit: BoundedHeadCommit<'_>)
    opens_invariants none
    no_unwind
{
    std::mem::forget(commit);
}

/// Suppresses the unwind-only [`HeadCommit`] destructor once the verified normal-return
/// [`QueueWord::sc_commit_spsc_head`] store has already published `head`.
#[verifier::external_body]
#[inline(always)]
pub(super) fn forget_head_commit(commit: HeadCommit<'_>)
    opens_invariants none
    no_unwind
{
    core::mem::forget(commit);
}

/// Sets the multi-consumer batch limit on an unshared owning [`Arc<Core>`].
///
/// Panics if any producer or consumer handle has already been created from the owning queue.
#[verifier::external_body]
#[inline(always)]
pub(in crate::queues) fn set_unique_core_max_consume_batch<T, S: SlotStorage<T>>(
    core: &mut Arc<Core<T, S>>,
    batch: u64,
)
    requires batch > 0,
    ensures
        **final(core) == (**old(core)).with_batch_limit(batch),
        final(core).batch_limit() == batch,
{
    Arc::get_mut(core)
        .expect("configure the queue before creating its handles")
        .set_max_consume_batch(batch);
}

} // verus!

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
            let (_boxed, next) = unsafe { crate::queues::chunk::raw_owner::reclaim_chunk(chunk) };
            chunk = next;
        }
    }
}

// Verus only checks empty-mask Drop impls. Unwinding a consumer callback or item destructor
// can leave the head unpublished unless this unwind guard runs. Normal exits publish via the
// verified protocol and consume the guard with `forget_bounded_head_commit` or `forget_head_commit`.
impl Drop for BoundedHeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}

impl Drop for HeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}

#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/queues/core/linked_handoff.rs"]
mod linked_handoff;
