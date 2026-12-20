// verus: proven
use super::trusted::{make_queue, queue_is_empty, queue_size};
use super::{Queue, Role, SlotStorage, TaggedSlot};
use std::slice::Iter;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

/// An unbounded queue made of independent partitions.
///
/// Every partition has its own allocation and padded state.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedQueue<T, P: Role, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) queues: Vec<Queue<T, P, C, S>>,
}

impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    pub closed spec fn configured(&self) -> Seq<Queue<T, P, C, S>> {
        self.queues@
    }

    /// One partition whose chunks hold `chunk_size` slots, with no chunk pooling.
    pub fn new(chunk_size: usize) -> (queue: Self)
        ensures queue.configured().len() == 1,
    {
        Self::with_pool(1, chunk_size, 0)
    }

    /// `partitions` partitions, without chunk pooling.
    pub fn with_partitions(partitions: usize, chunk_size: usize) -> (queue: Self)
        requires partitions > 0,
        ensures queue.configured().len() == partitions,
    {
        Self::with_pool(partitions, chunk_size, 0)
    }

    /// `partitions` partitions, each keeping up to `max_pooled_chunks` retired chunks for reuse.
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero.
    pub fn with_pool(partitions: usize, chunk_size: usize, max_pooled_chunks: usize) -> (queue: Self)
        requires partitions > 0,
        ensures queue.configured().len() == partitions,
    {
        assert!(partitions > 0, "partitions must be positive");
        let mut queues = Vec::with_capacity(partitions);
        while queues.len() < partitions
            invariant queues@.len() <= partitions,
            decreases partitions - queues@.len(),
        {
            queues.push(make_queue(chunk_size, max_pooled_chunks));
        }
        Self { queues }
    }

    /// The queue behind one partition, or `None` if the index is out of bounds.
    #[inline]
    pub fn partition(&self, partition: usize) -> (queue: Option<&Queue<T, P, C, S>>)
        ensures
            queue.is_some() == (partition < self.configured().len()),
            queue is Some ==> *queue.unwrap() == self.configured()[partition as int],
    {
        self.queues.get(partition)
    }

    #[inline]
    pub(super) fn configured_iter(&self) -> (iter: Iter<'_, Queue<T, P, C, S>>)
        ensures IteratorSpec::remaining(&iter) == self.configured().as_ref(),
    {
        self.queues.as_slice().iter()
    }

    #[inline]
    pub fn partitions(&self) -> (partitions: usize)
        ensures partitions == self.configured().len(),
    {
        self.queues.len()
    }

    /// Always `u64::MAX`: partitions are unbounded.
    #[inline]
    pub fn capacity(&self) -> (capacity: u64)
        ensures capacity == u64::MAX,
    {
        u64::MAX
    }
}

pub type PartitionSample<P, R> = Option<(P, R)>;

pub open spec fn sampled_partition<P, R>(
    configured: Seq<P>, index: usize, result: Option<R>, observation: PartitionSample<P, R>,
) -> bool {
    if index < configured.len() {
        result.is_some() && observation == Some((configured[index as int], result.unwrap()))
    } else {
        result.is_none() && observation.is_none()
    }
}

} // verus!

macro_rules! partition_sample {
    ($inner:ident, $public:ident, $measure:ident, $output:ty, $doc:literal) => {
        verus! {
        impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
            #[inline]
            fn $inner(&self, index: usize)
                -> ((value, observation): (Option<$output>, Ghost<PartitionSample<Queue<T, P, C, S>, $output>>))
                ensures sampled_partition(self.configured(), index, value, observation@),
            {
                let Some(queue) = self.partition(index) else {
                    return (None, Ghost(None));
                };
                let (value, Ghost(observation)) = $measure(queue);
                (Some(value), Ghost(Some(observation)))
            }
        }
        } // verus!

        #[verus_verify]
        impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
            #[doc = $doc]
            #[verus_spec(value =>
                with -> observation: Ghost<PartitionSample<Queue<T, P, C, S>, $output>>
                ensures sampled_partition(self.configured(), index, value, observation@),
            )]
            #[inline]
            pub fn $public(&self, index: usize) -> Option<$output> {
                let (value, _observation) = self.$inner(index);
                proof_with! { |= _observation }
                value
            }
        }
    }
}

partition_sample!(
    size_in,
    size,
    queue_size,
    u64,
    "Reserved slots in one partition, or `None` if the index is out of bounds."
);
partition_sample!(
    empty_in,
    is_empty_partition,
    queue_is_empty,
    bool,
    "Whether a partition is empty, or `None` if the index is out of bounds."
);
