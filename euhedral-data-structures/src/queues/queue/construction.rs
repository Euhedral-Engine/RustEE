// verus: proven
//! Public construction through the actual initialized shared Core.

use super::{Consumer, Core, Producer, Queue, Role, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::capacity_fits;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    pub closed spec fn supported_pool_limit(max: usize) -> bool { capacity_fits(max) }
}

} // verus!

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// An unbounded queue whose chunks hold `chunk_size` slots, rounded up to a power of two.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    pub fn new(chunk_size: usize) -> Self {
        proof! { crate::queues::verus::chunk_reuse::capacity_limit(); }
        Self::with_pool(chunk_size, 0)
    }

    /// Like [`new`](Self::new), keeping up to `max_pooled_chunks` retired chunks for reuse.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(requires Self::supported_pool_limit(max_pooled_chunks))]
    pub fn with_pool(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        proof_decl! {
            let tracked _producer;
            let tracked _producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked _first_slots;
        }
        let core = {
            proof_with! { => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(_first_slots)) }
            Core::new(chunk_size, max_pooled_chunks, false, false)
        };
        Self::from_core(core)
    }

    /// A queue that holds exactly `capacity` elements: `offer` fails when it is full.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= capacity < MAX_SIZE` (`1 << 30`), or if the chunk's slot allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(requires 1 <= capacity < MAX_SIZE)]
    pub fn bounded(capacity: usize) -> Self {
        proof_decl! {
            let tracked _producer;
            let tracked _producer_seen;
            let tracked _consumer;
            let tracked _consumer_seen;
            let tracked _first_slots;
        }
        let core = {
            proof_with! { => (Tracked(_producer), Tracked(_producer_seen), Tracked(_consumer), Tracked(_consumer_seen), Tracked(_first_slots)) }
            Core::bounded(capacity, false, false)
        };
        Self::from_core(core)
    }

    /// Creates an unbounded queue and its initial producer and consumer.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>)
        ensures
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@),
    )]
    pub fn new_with_handles(chunk_size: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            crate::queues::verus::chunk_reuse::capacity_limit();
            let tracked producer_seen;
            let tracked consumer_seen;
        }
        let out = {
            proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen)) }
            Self::with_pool_and_handles(chunk_size, 0)
        };
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen)) }
        out
    }

    /// Creates an unbounded queue with chunk reuse and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>)
        requires Self::supported_pool_limit(max_pooled_chunks),
        ensures
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@),
    )]
    pub fn with_pool_and_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked _first_slots;
        }
        let core = {
            proof_with! { => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(_first_slots)) }
            Core::new(chunk_size, max_pooled_chunks, !P::MULTI, !C::MULTI)
        };
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.1.can_use_at(producer_seen@);
            out.2.can_use_at(consumer_seen@);
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen)) }
        out
    }

    /// Creates a bounded queue and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= capacity < MAX_SIZE` (`1 << 30`), or if the chunk's slot allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(out =>
        with -> seen: (Tracked<ViewSeen>, Tracked<ViewSeen>)
        requires 1 <= capacity < MAX_SIZE,
        ensures
            !P::MULTI ==> out.0.producer_here(&out.1) && out.1.can_use(seen.0@@),
            !C::MULTI ==> out.0.consumer_here(&out.2) && out.2.can_use(seen.1@@),
    )]
    pub fn bounded_with_handles(capacity: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        proof_decl! {
            let tracked producer;
            let tracked producer_seen;
            let tracked consumer;
            let tracked consumer_seen;
            let tracked _first_slots;
        }
        let core = {
            proof_with! { => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(_first_slots)) }
            Core::bounded(capacity, !P::MULTI, !C::MULTI)
        };
        let out = {
            proof_with! { Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen) }
            Self::from_core_with_handles(core)
        };
        proof! {
            out.1.can_use_at(producer_seen@);
            out.2.can_use_at(consumer_seen@);
        }
        proof_with! { |= (Tracked(producer_seen), Tracked(consumer_seen)) }
        out
    }
}
