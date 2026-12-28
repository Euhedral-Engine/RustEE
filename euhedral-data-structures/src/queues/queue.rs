// verus: proven
//! Queue variants and their producer and consumer handles.
//!
//! A [`Queue`] enforces single-role exclusion by issuing at most one live handle for that role.
//! Producing or consuming items through that handle requires `&mut self`. Multi-role handles can be
//! cloned.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::core::Core;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

mod batch;
mod construction;
pub(super) mod consumer_claims;
#[cfg(verus_keep_ghost)]
pub use consumer_claims::ClearedPrefix;
mod mpmc;
#[cfg(verus_keep_ghost)]
pub use mpmc::{MpPublications, MpRead};
pub(super) mod role_types;
pub(super) mod sink;
mod spsc;

pub use batch::QueuedBatch;
pub use role_types::{Consumer, Multi, Producer, Queue, Role, Single};
pub use sink::Sink;

/// Single producer, single consumer.
pub type SpscQueue<T> = Queue<T, Single, Single, TaggedSlot<T>>;
/// Multiple producers, single consumer.
pub type MpscQueue<T> = Queue<T, Multi, Single, TaggedSlot<T>>;
/// Single producer, multiple consumers.
pub type SpmcQueue<T> = Queue<T, Single, Multi, TaggedSlot<T>>;
/// Multiple producers, multiple consumers.
pub type MpmcQueue<T> = Queue<T, Multi, Multi, TaggedSlot<T>>;

/// Single producer, single consumer backed by single-word [`PointerSlot`]s.
pub type PointerSpscQueue<T> = Queue<T, Single, Single, PointerSlot<T>>;
/// Multiple producers, single consumer backed by single-word [`PointerSlot`]s.
pub type PointerMpscQueue<T> = Queue<T, Multi, Single, PointerSlot<T>>;
/// Single producer, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PointerSpmcQueue<T> = Queue<T, Single, Multi, PointerSlot<T>>;
/// Multiple producers, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PointerMpmcQueue<T> = Queue<T, Multi, Multi, PointerSlot<T>>;

verus! {

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// Invariant namespace used by the chunk recycler ring.
    pub open spec fn recycler_namespace(&self) -> int {
        1
    }
}

} // verus!

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// Retired chunks idle in the pool at rest, or a bounded estimate during concurrent reuse.
    #[verus_spec(count =>
        ensures
            count <= self.pool_limit(),
            self.requested_bounded_capacity().is_some() ==> count == 0,
        opens_invariants [self.recycler_namespace()]
        no_unwind
    )]
    pub fn pooled_chunks(&self) -> usize {
        proof_decl! {
            let tracked mut view = ViewSeen::new();
            let ghost _sampled;
            self.bind_arc();
            self.bind_pool_limit();
        }
        {
            proof_with! { Tracked(&mut view), Tracked(None) => Ghost(_sampled) }
            self.core.pooled_chunks()
        }
    }

    /// Chunks allocated fresh over the queue's lifetime, not counting the first or reused ones.
    #[verus_spec(count =>
        ensures true,
        no_unwind
    )]
    pub fn chunks_allocated(&self) -> usize {
        self.core.chunks_allocated()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/queues/queue.rs"]
mod tests;
