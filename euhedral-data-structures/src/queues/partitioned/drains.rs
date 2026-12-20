// verus: proven
use super::super::partition_traversal::{
    PartitionDrain, PartitionEvent, PartitionResult, drain_partitions,
};
#[cfg(verus_keep_ghost)]
use super::super::partition_traversal::{drain_visits, visits_select};
use super::trusted::{drain_multi, drain_single};
use super::{Consumer, Multi, Role, Single, SlotStorage, TaggedSlot};
use vstd::prelude::*;

verus! {

/// The consuming side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedConsumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) consumers: Vec<Consumer<T, C, S>>,
}

impl<T, C: Role, S: SlotStorage<T>> PartitionedConsumer<T, C, S> {
    pub closed spec fn consumer_partitions(&self) -> Seq<Consumer<T, C, S>> {
        self.consumers@
    }

    pub(super) proof fn consumer_view(&self)
        ensures self.consumer_partitions() == self.consumers@,
    {}
}

pub(super) struct DrainContext<R, C, F> {
    pub(super) consumers: R,
    pub(super) consume: C,
    pub(super) stop: F,
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&mut Vec<Consumer<T, Single, S>>, C, F>
{
    type Partition = Consumer<T, Single, S>;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64)
        -> PartitionResult<Self::Partition>
    {
        let (count, observation, _) = drain_single(
            &mut self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        );
        (count, observation)
    }
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&Vec<Consumer<T, Multi, S>>, C, F>
{
    type Partition = Consumer<T, Multi, S>;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64)
        -> PartitionResult<Self::Partition>
    {
        let (count, observation, _) = drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        );
        (count, observation)
    }
}

pub open spec fn current<T>(value: T) -> T {
    value
}

} // verus!

macro_rules! partition_drains {
    ($role:ty, $recv:ty, $initial:ident $(, $borrow:tt)?) => {
        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Like [`Self::drain`], stopping before the first matching element of each partition.
            #[verus_spec(count =>
                with -> visits: Ghost<Seq<(usize, PartitionEvent<Consumer<T, $role, S>>)>>
                requires $initial(self).consumer_partitions().len() > 0,
                ensures
                    drain_visits(visits@, $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(visits@, $initial(self).consumer_partitions()),
                    visits@.len() == $initial(self).consumer_partitions().len() || count == limit,
            )]
            #[inline]
            pub fn drain_while<C, F>(self: $recv, consume: C, stop: F, limit: u64) -> u64
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (count, _visits) = self.drain_selected(consume, stop, limit, 0);
                proof_with! { |= _visits }
                count
            }

            /// Like [`Self::drain`], but starts at the wrapped index and visits each partition at most once.
            #[verus_spec(count =>
                with -> visits: Ghost<Seq<(usize, PartitionEvent<Consumer<T, $role, S>>)>>
                requires $initial(self).consumer_partitions().len() > 0,
                ensures
                    drain_visits(visits@, $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, count),
                    visits_select(visits@, $initial(self).consumer_partitions()),
                    visits@.len() == $initial(self).consumer_partitions().len() || count == limit,
            )]
            #[inline]
            pub fn drain_from<C>(self: $recv, consume: C, limit: u64, start_partition: usize) -> u64
            where C: FnMut(T),
            {
                let (count, _visits) = self.drain_selected(consume, |_: &T| false, limit, start_partition);
                proof_with! { |= _visits }
                count
            }

            #[verus_spec(result =>
                requires $initial(self).consumer_partitions().len() > 0,
                ensures
                    drain_visits(result.1@, $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, result.0),
                    visits_select(result.1@, $initial(self).consumer_partitions()),
                    result.1@.len() == $initial(self).consumer_partitions().len() || result.0 == limit,
            )]
            #[inline]
            fn drain_selected<C, F>(self: $recv, consume: C, stop: F, limit: u64, start_partition: usize)
                -> (u64, Ghost<Seq<(usize, PartitionEvent<Consumer<T, $role, S>>)>>)
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let partitions = self.consumers.len();
                let mut drain = DrainContext {
                    consumers: &$($borrow)? self.consumers,
                    consume,
                    stop,
                };
                drain_partitions(&mut drain, partitions, start_partition, limit)
            }
        }
    };
}

partition_drains!(Single, &mut Self, old, mut);
partition_drains!(Multi, &Self, current);
