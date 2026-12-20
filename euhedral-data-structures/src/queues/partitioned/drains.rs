// verus: proven
use super::super::partition_traversal::PartitionDrain;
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
    closed spec fn partition_count(&self) -> nat {
        self.consumers@.len()
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64) -> (count: u64) {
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
    closed spec fn partition_count(&self) -> nat {
        self.consumers@.len()
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64) -> (count: u64) {
        drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        )
    }
}

} // verus!
