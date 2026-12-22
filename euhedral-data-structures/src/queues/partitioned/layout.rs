// verus: proven
use super::super::queue::{Multi, Single};
use super::trusted::DispatchHistory;
#[cfg(verus_keep_ghost)]
use super::trusted::{consumer_queue, producer_queue, queue_parameters};
use super::trusted::{
    make_consumer, make_multi_consumer, make_multi_producer, make_producer, make_queue,
    make_queue_with_handles, queue_is_empty, queue_max_pool, queue_size,
};
use super::{Consumer, PartitionedConsumer, PartitionedProducer, Producer};
use super::{Queue, Role, SlotStorage, TaggedSlot};
use std::slice::Iter;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

/// Permission to issue dispatch histories while constructing a partition wrapper.
#[allow(dead_code, reason = "the issuance permission exists only in proofs")]
pub(super) tracked struct DispatchIssuer {
    ghost _private: (),
}

type IssuedProducer<T, P, S> = (
    bool, PartitionedProducer<T, P, S>, Tracked<DispatchHistory<Producer<T, P, S>, T>>,
);
type IssuedConsumer<T, C, S> = (
    bool, PartitionedConsumer<T, C, S>, Tracked<DispatchHistory<Consumer<T, C, S>, T>>,
);

type InitialHandles<T, P, C, S> = (
    PartitionedQueue<T, P, C, S>, PartitionedProducer<T, P, S>, PartitionedConsumer<T, C, S>,
);
type InitialHistories<T, P, C, S> = (
    DispatchHistory<Producer<T, P, S>, T>, DispatchHistory<Consumer<T, C, S>, T>,
);

type InitialQueue<T, P, C, S> = (InitialHandles<T, P, C, S>, Tracked<InitialHistories<T, P, C, S>>);

struct SingleCheckout;
struct MultiCheckout;

trait ProducerCheckout<T, P: Role, C: Role, S: SlotStorage<T>> {
    spec fn infallible() -> bool;

    fn checkout(queue: &Queue<T, P, C, S>) -> (handle: Option<Producer<T, P, S>>)
        ensures
            Self::infallible() ==> handle.is_some(),
            handle.is_some() ==> producer_queue(handle.unwrap()) == *queue;
}

impl<T, C: Role, S: SlotStorage<T>> ProducerCheckout<T, Single, C, S> for SingleCheckout {
    spec fn infallible() -> bool { false }

    #[inline]
    fn checkout(queue: &Queue<T, Single, C, S>) -> Option<Producer<T, Single, S>> {
        make_producer(queue)
    }
}

impl<T, C: Role, S: SlotStorage<T>> ProducerCheckout<T, Multi, C, S> for MultiCheckout {
    spec fn infallible() -> bool { true }

    #[inline]
    fn checkout(queue: &Queue<T, Multi, C, S>) -> Option<Producer<T, Multi, S>> {
        Some(make_multi_producer(queue))
    }
}

trait ConsumerCheckout<T, P: Role, C: Role, S: SlotStorage<T>> {
    spec fn infallible() -> bool;

    fn checkout(queue: &Queue<T, P, C, S>) -> (handle: Option<Consumer<T, C, S>>)
        ensures
            Self::infallible() ==> handle.is_some(),
            handle.is_some() ==> consumer_queue(handle.unwrap()) == *queue;
}

impl<T, P: Role, S: SlotStorage<T>> ConsumerCheckout<T, P, Single, S> for SingleCheckout {
    spec fn infallible() -> bool { false }

    #[inline]
    fn checkout(queue: &Queue<T, P, Single, S>) -> Option<Consumer<T, Single, S>> {
        make_consumer(queue)
    }
}

impl<T, P: Role, S: SlotStorage<T>> ConsumerCheckout<T, P, Multi, S> for MultiCheckout {
    spec fn infallible() -> bool { true }

    #[inline]
    fn checkout(queue: &Queue<T, P, Multi, S>) -> Option<Consumer<T, Multi, S>> {
        Some(make_multi_consumer(queue))
    }
}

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

    pub open spec fn has_parameters(&self, chunk_size: usize, max_pooled_chunks: usize) -> bool {
        forall|i: int| 0 <= i < self.configured().len() ==>
            queue_parameters(#[trigger] self.configured()[i]) == (chunk_size, max_pooled_chunks)
    }

    /// One partition whose chunks hold `chunk_size` slots, with no chunk pooling.
    pub fn new(chunk_size: usize) -> (queue: Self)
        ensures queue.configured().len() == 1, queue.has_parameters(chunk_size, 0), queue.configured().no_duplicates(),
    {
        Self::with_pool(1, chunk_size, 0)
    }

    /// `partitions` partitions, without chunk pooling.
    pub fn with_partitions(partitions: usize, chunk_size: usize) -> (queue: Self)
        requires partitions > 0,
        ensures queue.configured().len() == partitions, queue.has_parameters(chunk_size, 0), queue.configured().no_duplicates(),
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
        ensures queue.configured().len() == partitions, queue.has_parameters(chunk_size, max_pooled_chunks), queue.configured().no_duplicates(),
    {
        assert!(partitions > 0, "partitions must be positive");
        let mut queues = Vec::with_capacity(partitions);
        while queues.len() < partitions
            invariant
                queues@.len() <= partitions,
                queues@.no_duplicates(),
                forall|i: int| 0 <= i < queues@.len() ==>
                    queue_parameters(#[trigger] queues@[i]) == (chunk_size, max_pooled_chunks),

            decreases partitions - queues@.len(),
        {
            let ghost prior = queues@;
            let queue = make_queue(chunk_size, max_pooled_chunks, Ghost(prior));
            queues.push(queue);
            proof {
                assert(prior.push(queue).no_duplicates());
            }
        }
        Self { queues }
    }

    pub open spec fn initial_handles_match(
        &self,
        producer: PartitionedProducer<T, P, S>,
        consumer: PartitionedConsumer<T, C, S>,
        histories: InitialHistories<T, P, C, S>,
    ) -> bool {
        let (produced, consumed) = histories;
        let producers = producer.producer_partitions();
        let consumers = consumer.consumer_partitions();
        &&& producers.len() == self.configured().len()
        &&& consumers.len() == self.configured().len()
        &&& producers.no_duplicates()
        &&& consumers.no_duplicates()
        &&& forall|i: int| 0 <= i < producers.len() ==>
            producer_queue(#[trigger] producers[i]) == self.configured()[i]
        &&& forall|i: int| 0 <= i < consumers.len() ==>
            consumer_queue(#[trigger] consumers[i]) == self.configured()[i]
        &&& produced.matches(producer.dispatch_identity(), producers)
        &&& consumed.matches(consumer.dispatch_identity(), consumers)
        &&& produced.events().len() == 0
        &&& consumed.events().len() == 0
    }

    fn initial_handles(
        partitions: usize, chunk_size: usize, max_pooled_chunks: usize,
    ) -> ((roles, histories): InitialQueue<T, P, C, S>)
        requires partitions > 0,
        ensures
            roles.0.configured().len() == partitions,
            roles.0.has_parameters(chunk_size, max_pooled_chunks),
            roles.0.configured().no_duplicates(),
            roles.0.initial_handles_match(roles.1, roles.2, histories@),
    {
        assert!(partitions > 0, "partitions must be positive");
        let mut queues = Vec::with_capacity(partitions);
        let mut producers = Vec::with_capacity(partitions);
        let mut consumers = Vec::with_capacity(partitions);
        while queues.len() < partitions
            invariant
                queues@.len() <= partitions,
                queues@.no_duplicates(),
                queues@.len() == producers@.len() == consumers@.len(),
                forall|i: int| 0 <= i < queues@.len() ==>
                    queue_parameters(#[trigger] queues@[i]) == (chunk_size, max_pooled_chunks),
                forall|i: int| 0 <= i < queues@.len() ==>
                    producer_queue(#[trigger] producers@[i]) == queues@[i],
                forall|i: int| 0 <= i < queues@.len() ==>
                    consumer_queue(#[trigger] consumers@[i]) == queues@[i],
            decreases partitions - queues@.len(),
        {
            let (queue, producer, consumer) = make_queue_with_handles(chunk_size, max_pooled_chunks, Ghost(queues@));
            queues.push(queue);
            producers.push(producer);
            consumers.push(consumer);
        }
        let queue = Self { queues };
        let (_, producer, Tracked(produced)) = queue.pack_producer(producers);
        let (_, consumer, Tracked(consumed)) = queue.pack_consumer(consumers);
        ((queue, producer, consumer), Tracked((produced, consumed)))
    }

    /// A producer for every partition. For a single producer, this takes every partition's role.
    fn create_producer<A: ProducerCheckout<T, P, C, S>>(&self) -> ((complete, producer, history): IssuedProducer<T, P, S>)
        ensures
            complete == (producer.producer_partitions().len() == self.configured().len()),
            A::infallible() ==> complete,
            producer.producer_partitions().len() <= self.configured().len(),
            history@.matches(producer.dispatch_identity(), producer.producer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates(),
            forall|i: int| 0 <= i < producer.producer_partitions().len() ==>
                producer_queue(#[trigger] producer.producer_partitions()[i]) == self.configured()[i],
    {
        let ghost configured = self.configured();
        let len = self.queues.len();
        let mut producers = Vec::<Producer<T, P, S>>::with_capacity(len);
        while producers.len() < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                producers@.len() <= len,
                forall|i: int| 0 <= i < producers@.len() ==>
                    producer_queue(#[trigger] producers@[i]) == configured[i],
            decreases len - producers@.len(),
        {
            let producer = A::checkout(&self.queues[producers.len()]);
            if producer.is_none() {
                return self.pack_producer(producers);
            }
            producers.push(producer.unwrap());
        }
        self.pack_producer(producers)
    }

    fn pack_producer(&self, producers: Vec<Producer<T, P, S>>)
        -> ((complete, producer, history): IssuedProducer<T, P, S>)
        requires
            producers@.len() <= self.configured().len(),
            forall|i: int| 0 <= i < producers@.len() ==>
                producer_queue(#[trigger] producers@[i]) == self.configured()[i],
        ensures
            complete == (producer.producer_partitions().len() == self.configured().len()),
            producer.producer_partitions() == producers@,
            history@.matches(producer.dispatch_identity(), producer.producer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates(),
    {
        let ghost configured = self.configured();
        let complete = producers.len() == self.queues.len();
        let tracked history = DispatchHistory::issue(DispatchIssuer { _private: () }, producers@);
        let result = PartitionedProducer { producers, _identity: Ghost(history.owner()) };
        proof {
            result.producer_view();
            if configured.no_duplicates() {
                assert forall|i: int, j: int| 0 <= i < j < result.producer_partitions().len() implies
                    #[trigger] result.producer_partitions()[i] != #[trigger] result.producer_partitions()[j] by {
                    assert(configured[i] != configured[j]);
                }
            }
        }
        (complete, result, Tracked(history))
    }

    /// A consumer for every partition. For a single consumer, this takes every partition's role.
    fn create_consumer<A: ConsumerCheckout<T, P, C, S>>(&self) -> ((complete, consumer, history): IssuedConsumer<T, C, S>)
        ensures
            complete == (consumer.consumer_partitions().len() == self.configured().len()),
            A::infallible() ==> complete,
            consumer.consumer_partitions().len() <= self.configured().len(),
            history@.matches(consumer.dispatch_identity(), consumer.consumer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates(),
            forall|i: int| 0 <= i < consumer.consumer_partitions().len() ==>
                consumer_queue(#[trigger] consumer.consumer_partitions()[i]) == self.configured()[i],
    {
        let ghost configured = self.configured();
        let len = self.queues.len();
        let mut consumers = Vec::<Consumer<T, C, S>>::with_capacity(len);
        while consumers.len() < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                consumers@.len() <= len,
                forall|i: int| 0 <= i < consumers@.len() ==>
                    consumer_queue(#[trigger] consumers@[i]) == configured[i],
            decreases len - consumers@.len(),
        {
            let consumer = A::checkout(&self.queues[consumers.len()]);
            if consumer.is_none() {
                return self.pack_consumer(consumers);
            }
            consumers.push(consumer.unwrap());
        }
        self.pack_consumer(consumers)
    }

    fn pack_consumer(&self, consumers: Vec<Consumer<T, C, S>>)
        -> ((complete, consumer, history): IssuedConsumer<T, C, S>)
        requires
            consumers@.len() <= self.configured().len(),
            forall|i: int| 0 <= i < consumers@.len() ==>
                consumer_queue(#[trigger] consumers@[i]) == self.configured()[i],
        ensures
            complete == (consumer.consumer_partitions().len() == self.configured().len()),
            consumer.consumer_partitions() == consumers@,
            history@.matches(consumer.dispatch_identity(), consumer.consumer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates(),
    {
        let ghost configured = self.configured();
        let complete = consumers.len() == self.queues.len();
        let tracked history = DispatchHistory::issue(DispatchIssuer { _private: () }, consumers@);
        let result = PartitionedConsumer { consumers, _identity: Ghost(history.owner()) };
        proof {
            result.consumer_view();
            if configured.no_duplicates() {
                assert forall|i: int, j: int| 0 <= i < j < result.consumer_partitions().len() implies
                    #[trigger] result.consumer_partitions()[i] != #[trigger] result.consumer_partitions()[j] by {
                    assert(configured[i] != configured[j]);
                }
            }
        }
        (complete, result, Tracked(history))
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

    #[inline]
    fn total_size(&self) -> ((total, observations): PartitionSamples<Queue<T, P, C, S>, u64>)
        ensures sampled_total(self.configured(), observations@, total),
    {
        let len = self.queues.len();
        let ghost configured = self.configured();
        let ghost mut observations = Seq::<(Queue<T, P, C, S>, u64)>::empty();
        let mut index = 0;
        let mut total = 0u64;
        while index < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                index == observations.len() <= len,
                sample_prefix(configured, observations),
                total as nat == min_sample_sum(observations),
            decreases len - index,
        {
            let (size, Ghost(observation)) = queue_size(&self.queues[index]);
            total = total.saturating_add(size);
            proof {
                let prior = observations;
                observations = observations.push(observation);
                assert(observations.drop_last() =~= prior);
            }
            index += 1;
        }
        (total, Ghost(observations))
    }

    #[inline]
    fn all_empty(&self) -> ((empty, observations): PartitionSamples<Queue<T, P, C, S>, bool>)
        ensures sampled_empty(self.configured(), observations@, empty),
    {
        let len = self.queues.len();
        let ghost configured = self.configured();
        let ghost mut observations = Seq::<(Queue<T, P, C, S>, bool)>::empty();
        let mut index = 0;
        while index < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                index == observations.len() <= len,
                sample_prefix(configured, observations),
                forall|i: int| 0 <= i < observations.len() ==> (#[trigger] observations[i]).1,
            decreases len - index,
        {
            let (empty, Ghost(observation)) = queue_is_empty(&self.queues[index]);
            proof { observations = observations.push(observation); }
            if !empty {
                return (false, Ghost(observations));
            }
            index += 1;
        }
        (true, Ghost(observations))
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
type PartitionSamples<P, R> = (R, Ghost<Seq<(P, R)>>);

pub open spec fn sampled_partition<P, R>(
    configured: Seq<P>, index: usize, result: Option<R>, observation: PartitionSample<P, R>,
) -> bool {
    if index < configured.len() {
        result.is_some() && observation == Some((configured[index as int], result.unwrap()))
    } else {
        result.is_none() && observation.is_none()
    }
}

pub open spec fn sample_prefix<P, R>(configured: Seq<P>, observations: Seq<(P, R)>) -> bool {
    &&& observations.len() <= configured.len()
    &&& forall|i: int| 0 <= i < observations.len() ==> (#[trigger] observations[i]).0 == configured[i]
}

pub open spec fn sample_sum<P>(observations: Seq<(P, u64)>) -> nat
    decreases observations.len(),
{
    if observations.len() == 0 {
        0
    } else {
        sample_sum(observations.drop_last()) + observations.last().1 as nat
    }
}

pub open spec fn min_sample_sum<P>(observations: Seq<(P, u64)>) -> nat {
    if sample_sum(observations) < u64::MAX { sample_sum(observations) } else { u64::MAX as nat }
}

pub open spec fn sampled_total<P>(configured: Seq<P>, observations: Seq<(P, u64)>, total: u64) -> bool {
    &&& sample_prefix(configured, observations)
    &&& observations.len() == configured.len()
    &&& total as nat == min_sample_sum(observations)
}

pub open spec fn sampled_empty<P>(configured: Seq<P>, observations: Seq<(P, bool)>, empty: bool) -> bool {
    &&& sample_prefix(configured, observations)
    &&& if empty { observations.len() == configured.len() } else { observations.len() > 0 }
    &&& forall|i: int| 0 <= i < observations.len() ==> {
        (#[trigger] observations[i]).1 == (empty || i + 1 < observations.len())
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

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    /// Creates partitions with chunk pooling and issues their initial handles.
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero or rounding `max_pooled_chunks` up to a power of two
    /// would overflow, such as with `usize::MAX`. The partition, handle, chunk, and pool storage
    /// allocations must each fit within `isize::MAX` bytes.
    #[verus_spec(roles =>
        with -> histories: Tracked<InitialHistories<T, P, C, S>>
        requires partitions > 0,
        ensures
            roles.0.configured().len() == partitions,
            roles.0.has_parameters(chunk_size, max_pooled_chunks),
            roles.0.configured().no_duplicates(),
            roles.0.initial_handles_match(roles.1, roles.2, histories@),
    )]
    pub fn with_pool_and_handles(
        partitions: usize,
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> InitialHandles<T, P, C, S> {
        let (roles, _histories) = Self::initial_handles(partitions, chunk_size, max_pooled_chunks);
        proof_with! { |= _histories }
        roles
    }

    /// Creates partitions with no chunk pooling and issues their initial handles.
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero or a partition, handle, or chunk storage allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(roles =>
        with -> histories: Tracked<InitialHistories<T, P, C, S>>
        requires partitions > 0,
        ensures
            roles.0.configured().len() == partitions,
            roles.0.has_parameters(chunk_size, 0),
            roles.0.configured().no_duplicates(),
            roles.0.initial_handles_match(roles.1, roles.2, histories@),
    )]
    pub fn with_partitions_and_handles(
        partitions: usize,
        chunk_size: usize,
    ) -> InitialHandles<T, P, C, S> {
        let (roles, _histories) = Self::initial_handles(partitions, chunk_size, 0);
        proof_with! { |= _histories }
        roles
    }

    /// Creates one partition and issues its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    #[verus_spec(roles =>
        with -> histories: Tracked<InitialHistories<T, P, C, S>>
        ensures
            roles.0.configured().len() == 1,
            roles.0.has_parameters(chunk_size, 0),
            roles.0.configured().no_duplicates(),
            roles.0.initial_handles_match(roles.1, roles.2, histories@),
    )]
    pub fn new_with_handles(chunk_size: usize) -> InitialHandles<T, P, C, S> {
        let (roles, _histories) = Self::initial_handles(1, chunk_size, 0);
        proof_with! { |= _histories }
        roles
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> PartitionedQueue<T, Multi, C, S> {
    /// A producer for every partition.
    #[verus_spec(producer =>
        with -> history: Tracked<DispatchHistory<Producer<T, Multi, S>, T>>
        ensures
            producer.producer_partitions().len() == self.configured().len(),
            self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates(),
            forall|i: int| 0 <= i < self.configured().len() ==>
                producer_queue(#[trigger] producer.producer_partitions()[i]) == self.configured()[i],
            history@.matches(producer.dispatch_identity(), producer.producer_partitions()),
            history@.events().len() == 0,
    )]
    pub fn producer(&self) -> PartitionedProducer<T, Multi, S> {
        let (_, producer, _history) = self.create_producer::<MultiCheckout>();
        proof_with! { |= _history }
        producer
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> PartitionedQueue<T, P, Multi, S> {
    /// A consumer for every partition.
    #[verus_spec(consumer =>
        with -> history: Tracked<DispatchHistory<Consumer<T, Multi, S>, T>>
        ensures
            consumer.consumer_partitions().len() == self.configured().len(),
            self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates(),
            forall|i: int| 0 <= i < self.configured().len() ==>
                consumer_queue(#[trigger] consumer.consumer_partitions()[i]) == self.configured()[i],
            history@.matches(consumer.dispatch_identity(), consumer.consumer_partitions()),
            history@.events().len() == 0,
    )]
    pub fn consumer(&self) -> PartitionedConsumer<T, Multi, S> {
        let (_, consumer, _history) = self.create_consumer::<MultiCheckout>();
        proof_with! { |= _history }
        consumer
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> PartitionedQueue<T, Single, C, S> {
    /// Takes every partition's single producer, or releases the acquired prefix if a role is held.
    #[verus_spec(result =>
        with -> history: Tracked<Option<DispatchHistory<Producer<T, Single, S>, T>>>
        ensures
            result.is_some() == history@.is_some(),
            result.is_some() ==> {
                let producer = result.unwrap();
                &&& producer.producer_partitions().len() == self.configured().len()
                &&& (self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates())
                &&& forall|i: int| 0 <= i < self.configured().len() ==>
                    producer_queue(#[trigger] producer.producer_partitions()[i]) == self.configured()[i]
                &&& history@.unwrap().matches(producer.dispatch_identity(), producer.producer_partitions())
                &&& history@.unwrap().events().len() == 0
            },
    )]
    pub fn try_producer(&self) -> Option<PartitionedProducer<T, Single, S>> {
        let (complete, producer, _history) = self.create_producer::<SingleCheckout>();
        let _result_history = verus_exec_expr! {{
            Tracked(if complete { Some(_history.get()) } else { None })
        }};
        proof_with! { |= _result_history }
        if complete { Some(producer) } else { None }
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> PartitionedQueue<T, P, Single, S> {
    /// Takes every partition's single consumer, or releases the acquired prefix if a role is held.
    #[verus_spec(result =>
        with -> history: Tracked<Option<DispatchHistory<Consumer<T, Single, S>, T>>>
        ensures
            result.is_some() == history@.is_some(),
            result.is_some() ==> {
                let consumer = result.unwrap();
                &&& consumer.consumer_partitions().len() == self.configured().len()
                &&& (self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates())
                &&& forall|i: int| 0 <= i < self.configured().len() ==>
                    consumer_queue(#[trigger] consumer.consumer_partitions()[i]) == self.configured()[i]
                &&& history@.unwrap().matches(consumer.dispatch_identity(), consumer.consumer_partitions())
                &&& history@.unwrap().events().len() == 0
            },
    )]
    pub fn try_consumer(&self) -> Option<PartitionedConsumer<T, Single, S>> {
        let (complete, consumer, _history) = self.create_consumer::<SingleCheckout>();
        let _result_history = verus_exec_expr! {{
            Tracked(if complete { Some(_history.get()) } else { None })
        }};
        proof_with! { |= _result_history }
        if complete { Some(consumer) } else { None }
    }
}

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    /// Retired chunks each partition may keep.
    #[verus_spec(capacity =>
        with -> observation: Ghost<(Queue<T, P, C, S>, usize)>
        requires self.configured().len() > 0,
        ensures
            observation@ == (self.configured()[0], capacity),
            capacity == queue_parameters(self.configured()[0]).1,
    )]
    pub fn max_pooled_chunks(&self) -> usize {
        let (capacity, _observation) = queue_max_pool(&self.queues[0]);
        proof_with! { |= _observation }
        capacity
    }

    /// Sums the partition size estimates, saturating at `u64::MAX`.
    /// The count is exact at rest up to that limit when each partition is within its
    /// [idle-size bounds](Queue::size_long). Concurrent visits sample each partition separately.
    #[verus_spec(total =>
        with -> observations: Ghost<Seq<(Queue<T, P, C, S>, u64)>>
        ensures sampled_total(self.configured(), observations@, total),
    )]
    pub fn size_long(&self) -> u64 {
        let (total, _observations) = self.total_size();
        proof_with! { |= _observations }
        total
    }

    /// Reports whether every partition's size estimate was zero when sampled.
    /// The samples can come from different times during concurrent activity.
    #[verus_spec(empty =>
        with -> observations: Ghost<Seq<(Queue<T, P, C, S>, bool)>>
        ensures sampled_empty(self.configured(), observations@, empty),
    )]
    pub fn is_empty(&self) -> bool {
        let (empty, _observations) = self.all_empty();
        proof_with! { |= _observations }
        empty
    }
}
