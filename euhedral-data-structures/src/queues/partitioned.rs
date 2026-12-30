// verus: proven
//! Queues split into independent partitions behind one handle pair (`Partitioned*Queue` upstream).
//!
//! Producers pick a partition; consumers visit them in order. There is no ordering between partitions.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::queue::{Consumer, Multi, Producer, Queue, Role, Single};
use crate::atomics::thread_random;
#[cfg(verus_keep_ghost)]
use crate::atomics::thread_random::RandomStep;
#[cfg(verus_keep_ghost)]
pub use crate::queues::verus::partitioned::credits::{
    DrainCredits, OfferBudget, OfferCredits, OfferMeter,
};
#[cfg(verus_keep_ghost)]
pub use crate::queues::verus::partitioned::{PartitionBatch, PartitionPeek, PartitionPoll};
pub use drains::PartitionedConsumer;
#[cfg(verus_keep_ghost)]
pub use layout::sample_sum;
pub use layout::{PartitionRefusal, PartitionedQueue};
#[cfg(verus_keep_ghost)]
pub use mp_access::{PartitionedMpAccess, PartitionedMpHeads};
pub use producers::{OfferDestination, PartitionedProducer};
pub(super) use trusted::CallbackHistory;
pub use trusted::DispatchHistory;
pub use trusted::{CallbackReceipt, Dispatch};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

mod accessors;
mod drains;
mod layout;
#[cfg(verus_keep_ghost)]
mod mp_access;
mod producers;
mod targeted;
mod trusted;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/partitioned/clear.rs"]
mod clear;

/// Single producer, single consumer.
pub type PartitionedSpscQueue<T> = PartitionedQueue<T, Single, Single, TaggedSlot<T>>;
/// Multiple producers, single consumer.
pub type PartitionedMpscQueue<T> = PartitionedQueue<T, Multi, Single, TaggedSlot<T>>;
/// Single producer, multiple consumers.
pub type PartitionedSpmcQueue<T> = PartitionedQueue<T, Single, Multi, TaggedSlot<T>>;
/// Multiple producers, multiple consumers.
pub type PartitionedMpmcQueue<T> = PartitionedQueue<T, Multi, Multi, TaggedSlot<T>>;

/// Single producer, single consumer backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerSpscQueue<T> = PartitionedQueue<T, Single, Single, PointerSlot<T>>;
/// Multiple producers, single consumer backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerMpscQueue<T> = PartitionedQueue<T, Multi, Single, PointerSlot<T>>;
/// Single producer, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerSpmcQueue<T> = PartitionedQueue<T, Single, Multi, PointerSlot<T>>;
/// Multiple producers, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerMpmcQueue<T> = PartitionedQueue<T, Multi, Multi, PointerSlot<T>>;

#[verus_verify]
#[inline]
#[allow(
    clippy::extra_unused_type_parameters,
    reason = "the proof binds the seed to the erased dispatch history"
)]
#[verus_spec(seed =>
    with Tracked(history): Tracked<&mut DispatchHistory<H, T>> -> step: Ghost<RandomStep>
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Seed { seed }),
        step@.after == step@.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
        seed == thread_random::mix(step@.after),
    opens_invariants none
)]
fn partition_seed<H, T>() -> u64 {
    proof_decl! { let ghost step; }
    let seed = {
        proof_with! { => Ghost(step) }
        thread_random::next_u64()
    };
    proof! { history.append_seed(seed); }
    proof_with! { |= Ghost(step) }
    seed
}

verus! {

impl<T, S: SlotStorage<T>> PartitionedProducer<T, Multi, S> {
    pub open spec fn shares_producers(&self, other: &Self) -> bool {
        &&& other.producer_partitions().len() == self.producer_partitions().len()
        &&& other.dispatch_identity() == self.dispatch_identity()
        &&& other.acquired_views() == self.acquired_views()
        &&& other.checkout_view() == self.checkout_view()
        &&& forall|i: int| 0 <= i < self.producer_partitions().len() ==>
            (#[trigger] self.producer_partitions()[i]).shares_producer(&other.producer_partitions()[i])
            && other.producer_partitions()[i].requested_bounded_capacity()
                == self.producer_partitions()[i].requested_bounded_capacity()
    }

    fn clone_handle(&self) -> (cloned_handle: Self)
        ensures
            self.shares_producers(&cloned_handle),
            self.checked_out() ==> cloned_handle.checked_out(),
            self.checked_out() ==> cloned_handle.producer_partitions() == self.producer_partitions(),
    {
        let mut producers = Vec::with_capacity(self.producers.len());
        let mut index = 0usize;
        while index < self.producers.len()
            invariant
                index <= self.producers@.len(),
                producers@.len() == index,
                forall|i: int| 0 <= i < index ==>
                    (#[trigger] self.producers@[i]).shares_producer(&producers@[i])
                    && producers@[i].requested_bounded_capacity()
                        == self.producers@[i].requested_bounded_capacity()
                    && producers@[i].shared_handle()
                    && (self.producers@[i].shared_handle() ==> producers@[i] == self.producers@[i]),
            decreases self.producers@.len() - index,
        {
            producers.push(self.producers[index].clone());
            index += 1;
        }
        let cloned_handle = Self {
            producers,
            _identity: self._identity,
            _views: self._views,
            _initial: Ghost(producers@),
        };
        proof {
            self.producer_view();
            cloned_handle.producer_view();
            self.expose_views();
            cloned_handle.expose_views();
            Multi::permits_shared_ownership();
            if self.checked_out() {
                assert forall|i: int|
                    #![trigger cloned_handle.producer_partitions()[i]]
                    #![trigger cloned_handle.acquired_views().dom().contains(i)]
                    0 <= i < cloned_handle.producer_partitions().len() implies
                    cloned_handle.acquired_views().dom().contains(i)
                        && cloned_handle.checkout_view().contains(cloned_handle.acquired_views()[i]@)
                        && (Multi::MULTI ==> cloned_handle.producer_partitions()[i].shared_handle())
                        && (!Multi::MULTI ==> cloned_handle.producer_partitions()[i]
                            .droppable(cloned_handle.acquired_views()[i]@))
                        && cloned_handle.producer_partitions()[i] == self.producer_partitions()[i] by {
                    assert(self.producer_partitions()[i] == self.producers@[i]);
                };
                assert(cloned_handle.producer_partitions() =~= self.producer_partitions());
                assert forall|i: int| 0 <= i < cloned_handle.producers@.len() implies {
                    &&& (#[trigger] cloned_handle.producers@[i]).same_handle_as(&cloned_handle._initial@[i])
                    &&& cloned_handle.producers@[i].requested_bounded_capacity().is_none()
                    &&& cloned_handle._initial@[i].requested_bounded_capacity().is_none()
                    &&& (Multi::MULTI ==> cloned_handle.producers@[i] == cloned_handle._initial@[i])
                } by {
                    cloned_handle.producers@[i].same_handle_refl();
                    assert(self.producers@[i].requested_bounded_capacity().is_none());
                };
            }
        }
        cloned_handle
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    pub open spec fn shares_consumers(&self, other: &Self) -> bool {
        &&& other.consumer_partitions().len() == self.consumer_partitions().len()
        &&& other.dispatch_identity() == self.dispatch_identity()
        &&& other.acquired_views() == self.acquired_views()
        &&& other.checkout_view() == self.checkout_view()
        &&& forall|i: int| 0 <= i < self.consumer_partitions().len() ==>
            (#[trigger] self.consumer_partitions()[i]).shares_consumer(&other.consumer_partitions()[i])
            && other.consumer_partitions()[i].requested_bounded_capacity()
                == self.consumer_partitions()[i].requested_bounded_capacity()
    }

    fn clone_handle(&self) -> (cloned_handle: Self)
        ensures
            self.shares_consumers(&cloned_handle),
            self.handles_ready() ==> cloned_handle.handles_ready(),
            self.handles_ready() ==> cloned_handle.consumer_partitions() == self.consumer_partitions(),
            self.checked_out() ==> cloned_handle.checked_out(),
            self.checked_out() ==> cloned_handle.consumer_partitions() == self.consumer_partitions(),
    {
        let mut consumers = Vec::with_capacity(self.consumers.len());
        let mut index = 0usize;
        while index < self.consumers.len()
            invariant
                index <= self.consumers@.len(),
                consumers@.len() == index,
                forall|i: int| 0 <= i < index ==>
                    (#[trigger] self.consumers@[i]).shares_consumer(&consumers@[i])
                    && consumers@[i].requested_bounded_capacity()
                        == self.consumers@[i].requested_bounded_capacity()
                    && consumers@[i].shared_handle()
                    && (self.consumers@[i].shared_handle() ==> consumers@[i] == self.consumers@[i]),
            decreases self.consumers@.len() - index,
        {
            consumers.push(self.consumers[index].clone());
            index += 1;
        }
        let cloned_handle = Self {
            consumers,
            _identity: self._identity,
            _views: self._views,
            _initial: Ghost(consumers@),
        };
        proof {
            self.consumer_view();
            cloned_handle.consumer_view();
            self.expose_views();
            cloned_handle.expose_views();
            Multi::permits_shared_ownership();
            if self.handles_ready() {
                assert forall|i: int|
                    #![trigger cloned_handle.consumer_partitions()[i]]
                    #![trigger cloned_handle.acquired_views().dom().contains(i)]
                    0 <= i < cloned_handle.consumer_partitions().len() implies
                    cloned_handle.acquired_views().dom().contains(i)
                        && cloned_handle.checkout_view().contains(cloned_handle.acquired_views()[i]@)
                        && (Multi::MULTI ==> cloned_handle.consumer_partitions()[i].shared_handle())
                        && (!Multi::MULTI ==> cloned_handle.consumer_partitions()[i]
                            .droppable(cloned_handle.acquired_views()[i]@))
                        && cloned_handle.consumer_partitions()[i] == self.consumer_partitions()[i] by {
                    assert(self.consumer_partitions()[i] == self.consumers@[i]);
                };
                assert(cloned_handle.consumer_partitions() =~= self.consumer_partitions());
                assert forall|i: int| 0 <= i < cloned_handle.consumers@.len() implies {
                    &&& (#[trigger] cloned_handle.consumers@[i]).same_handle_as(&cloned_handle._initial@[i])
                    &&& cloned_handle.consumers@[i].requested_bounded_capacity().is_none()
                    &&& cloned_handle._initial@[i].requested_bounded_capacity().is_none()
                    &&& (Multi::MULTI ==> cloned_handle.consumers@[i] == cloned_handle._initial@[i])
                } by {
                    cloned_handle.consumers@[i].same_handle_refl();
                    assert(self.consumers@[i].requested_bounded_capacity().is_none());
                };
            }
        }
        cloned_handle
    }
}

} // verus!

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    /// Visits every partition in its configured order.
    #[inline]
    #[verus_spec(iter =>
        ensures
            IteratorSpec::obeys_prophetic_iter_laws(&iter),
            IteratorSpec::remaining(&iter) == self.configured().as_ref(),
            IteratorSpec::remaining(&iter).len() == self.configured().len(),
            IteratorSpec::produces(&iter) == Seq::new(self.configured().len(), |_i: int| true),
            IteratorSpec::decrease(&iter) is Some,
    )]
    pub fn iter_partitions(
        &self,
    ) -> impl ExactSizeIterator<Item = &Queue<T, P, C, S>> + DoubleEndedIterator {
        self.configured_iter()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Clone for PartitionedProducer<T, Multi, S> {
    #[verus_spec(cloned_handle =>
        ensures
            self.shares_producers(&cloned_handle),
            self.checked_out() ==> cloned_handle.checked_out(),
            self.checked_out() ==> cloned_handle.producer_partitions() == self.producer_partitions(),
    )]
    fn clone(&self) -> Self {
        self.clone_handle()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Clone for PartitionedConsumer<T, Multi, S> {
    #[verus_spec(cloned_handle =>
        ensures
            self.shares_consumers(&cloned_handle),
            self.handles_ready() ==> cloned_handle.handles_ready(),
            self.handles_ready() ==> cloned_handle.consumer_partitions() == self.consumer_partitions(),
            self.checked_out() ==> cloned_handle.checked_out(),
            self.checked_out() ==> cloned_handle.consumer_partitions() == self.consumer_partitions(),
    )]
    fn clone(&self) -> Self {
        self.clone_handle()
    }
}
