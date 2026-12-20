// verus: proven
use super::super::partition_traversal::{PartitionDrain, PartitionResult};
use super::trusted::{drain_multi, drain_single};
use super::{Consumer, Multi, Single, SlotStorage};
use vstd::prelude::*;

verus! {

pub(super) struct DrainContext<R, C, F> {
    pub(super) consumers: R,
    pub(super) consume: C,
    pub(super) stop: F,
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&mut [Consumer<T, Single, S>], C, F>
{
    type Partition = Consumer<T, Single, S>;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64)
        -> PartitionResult<Self::Partition>
    {
        drain_single(
            &mut self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        )
    }
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&[Consumer<T, Multi, S>], C, F>
{
    type Partition = Consumer<T, Multi, S>;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64)
        -> PartitionResult<Self::Partition>
    {
        drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        )
    }
}

} // verus!
