// verus: proven
use super::super::queue::{Multi, Single};
use super::trusted::DispatchHistory;
use super::trusted::{queue_is_empty, queue_size};
use super::{Consumer, PartitionedConsumer, PartitionedProducer, Producer};
use super::{Queue, Role, SlotStorage, TaggedSlot};
use crate::queues::consumer_claim::{FlagRefused, McIdle};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::GrowingStart;
use crate::queues::erased_queue_types::{ErasedGrowingStart, IdleSize, SizeObservation};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_slots;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::slice::Iter;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

broadcast use group_thread_view_axioms;

/// Permission to issue dispatch histories while constructing a partition wrapper.
#[allow(dead_code, reason = "the issuance permission exists only in proofs")]
pub(super) tracked struct DispatchIssuer {
    ghost _private: (),
}

/// The claim flag a partition refused while the whole-queue role was being taken.
#[allow(dead_code, reason = "only the proof reads the refusal")]
pub tracked struct PartitionRefusal {
    tracked refused: FlagRefused,
    ghost partition: int,
    ghost after: ThreadView,
}

impl PartitionRefusal {
    /// The index of the partition that refused.
    pub closed spec fn partition(&self) -> int { self.partition }

    /// Whether the refusal is of `queue`'s producer flag.
    pub closed spec fn refuses_producer<T, P: Role, C: Role, S: SlotStorage<T>>(
        &self, queue: Queue<T, P, C, S>,
    ) -> bool {
        &&& self.refused.attempted(ThreadView::empty(), self.after)
        &&& self.refused.flag() == queue.arc().role_fields().producer_flag().id()
        &&& self.refused.cell() == queue.arc().role_fields().producer_flag().loc()
    }

    /// Whether the refusal is of `queue`'s consumer flag.
    pub closed spec fn refuses_consumer<T, P: Role, C: Role, S: SlotStorage<T>>(
        &self, queue: Queue<T, P, C, S>,
    ) -> bool {
        &&& self.refused.attempted(ThreadView::empty(), self.after)
        &&& self.refused.flag() == queue.arc().role_fields().consumer_flag().id()
        &&& self.refused.cell() == queue.arc().role_fields().consumer_flag().loc()
    }
}

type PackedProducer<T, P, S> = (
    bool, PartitionedProducer<T, P, S>, Tracked<DispatchHistory<Producer<T, P, S>, T>>,
);
type PackedConsumer<T, C, S> = (
    bool, PartitionedConsumer<T, C, S>, Tracked<DispatchHistory<Consumer<T, C, S>, T>>,
);
type IssuedProducer<T, P, S> = (
    bool, PartitionedProducer<T, P, S>, Tracked<DispatchHistory<Producer<T, P, S>, T>>,
    Tracked<Option<PartitionRefusal>>,
);
type IssuedConsumer<T, C, S> = (
    bool, PartitionedConsumer<T, C, S>, Tracked<DispatchHistory<Consumer<T, C, S>, T>>,
    Tracked<Option<PartitionRefusal>>,
);

type InitialHandles<T, P, C, S> = (
    PartitionedQueue<T, P, C, S>, PartitionedProducer<T, P, S>, PartitionedConsumer<T, C, S>,
);
type InitialHistories<T, P, C, S> = (
    DispatchHistory<Producer<T, P, S>, T>, DispatchHistory<Consumer<T, C, S>, T>,
);

type InitialQueue<T, P, C, S> = (
    InitialHandles<T, P, C, S>,
    Tracked<InitialHistories<T, P, C, S>>,
    Tracked<Map<int, ErasedGrowingStart<T, S>>>,
    Tracked<Option<Map<int, McIdle>>>,
);

type BornPartitionedQueue<T, P, C, S> = (
    PartitionedQueue<T, P, C, S>,
    Tracked<Map<int, ErasedGrowingStart<T, S>>>,
);

struct SingleCheckout;
struct MultiCheckout;

type CheckedProducer<T, P, S> = (Option<Producer<T, P, S>>, Tracked<Option<FlagRefused>>, Tracked<ViewSeen>);
type CheckedConsumer<T, C, S> = (Option<Consumer<T, C, S>>, Tracked<Option<FlagRefused>>, Tracked<ViewSeen>);

trait ProducerCheckout<T, P: Role, C: Role, S: SlotStorage<T>> {
    spec fn infallible() -> bool;

    fn checkout(queue: &Queue<T, P, C, S>) -> (checked: CheckedProducer<T, P, S>)
        requires
            queue.producer_checkout_ready(ThreadView::empty()),
            queue.requested_bounded_capacity().is_none(),
            !P::MULTI ==> queue.spsc_ready(),
            P::MULTI ==> queue.mp_ready(),
        ensures
            Self::infallible() ==> checked.0.is_some(),
            checked.0.is_some() ==> queue.issued_producer(&checked.0.unwrap())
                && checked.0.unwrap().requested_bounded_capacity().is_none(),
            checked.0.is_some() && !P::MULTI ==> checked.0.unwrap().droppable(checked.2@@)
                && checked.0.unwrap().spsc_attached_at(checked.2@@),
            checked.0.is_none() ==> (checked.1@ matches Some(refusal)
                && refusal.attempted(ThreadView::empty(), checked.2@@)
                && refusal.flag() == queue.arc().role_fields().producer_flag().id()
                && refusal.cell() == queue.arc().role_fields().producer_flag().loc());
}

impl<T, C: Role, S: SlotStorage<T>> ProducerCheckout<T, Single, C, S> for SingleCheckout {
    spec fn infallible() -> bool { false }

    #[inline]
    fn checkout(queue: &Queue<T, Single, C, S>) -> CheckedProducer<T, Single, S> {
        let checked = queue.first_producer_checkout();
        proof {
            Single::requires_exclusive_ownership();
            if let Some(handle) = &checked.0 {
                queue.producer_origin(handle);
                handle.attach_spsc_from_queue(queue, checked.2@@);
            }
        }
        checked
    }
}

impl<T, C: Role, S: SlotStorage<T>> ProducerCheckout<T, Multi, C, S> for MultiCheckout {
    spec fn infallible() -> bool { true }

    #[inline]
    fn checkout(queue: &Queue<T, Multi, C, S>) -> CheckedProducer<T, Multi, S> {
        proof { Multi::permits_shared_ownership(); }
        let producer = queue.producer();
        (Some(producer), Tracked(None), Tracked(ViewSeen::new()))
    }
}

trait ConsumerCheckout<T, P: Role, C: Role, S: SlotStorage<T>> {
    spec fn infallible() -> bool;

    fn checkout(queue: &Queue<T, P, C, S>) -> (checked: CheckedConsumer<T, C, S>)
        requires
            queue.consumer_checkout_ready(ThreadView::empty()),
            queue.requested_bounded_capacity().is_none(),
            !P::MULTI ==> queue.spsc_ready(),
            P::MULTI ==> queue.mp_ready(),
        ensures
            Self::infallible() ==> checked.0.is_some(),
            checked.0.is_some() ==> queue.issued_consumer(&checked.0.unwrap())
                && checked.0.unwrap().requested_bounded_capacity().is_none(),
            checked.0.is_some() && !C::MULTI ==> checked.0.unwrap().droppable(checked.2@@)
                && (checked.0.unwrap().spsc_attached_at(checked.2@@)
                    || checked.0.unwrap().mp_attached_at(checked.2@@)),
            checked.0.is_none() ==> (checked.1@ matches Some(refusal)
                && refusal.attempted(ThreadView::empty(), checked.2@@)
                && refusal.flag() == queue.arc().role_fields().consumer_flag().id()
                && refusal.cell() == queue.arc().role_fields().consumer_flag().loc());
}

impl<T, P: Role, S: SlotStorage<T>> ConsumerCheckout<T, P, Single, S> for SingleCheckout {
    spec fn infallible() -> bool { false }

    #[inline]
    fn checkout(queue: &Queue<T, P, Single, S>) -> CheckedConsumer<T, Single, S> {
        let checked = queue.first_consumer_checkout();
        proof {
            Single::requires_exclusive_ownership();
            if let Some(handle) = &checked.0 {
                if !P::MULTI {
                    handle.attach_spsc_from_queue(queue, checked.2@@);
                } else {
                    handle.attach_mp_from_queue(queue, checked.2@@);
                }
            }
        }
        checked
    }
}

impl<T, P: Role, S: SlotStorage<T>> ConsumerCheckout<T, P, Multi, S> for MultiCheckout {
    spec fn infallible() -> bool { true }

    #[inline]
    fn checkout(queue: &Queue<T, P, Multi, S>) -> CheckedConsumer<T, Multi, S> {
        proof { Multi::permits_shared_ownership(); }
        let consumer = queue.consumer();
        (Some(consumer), Tracked(None), Tracked(ViewSeen::new()))
    }
}

proof fn join_views(tracked views: &Map<int, ViewSeen>, count: int) -> (tracked seen: ViewSeen)
    requires
        count >= 0,
        forall|i: int| 0 <= i < count ==> #[trigger] views.dom().contains(i),
    ensures
        forall|i: int| 0 <= i < count ==> seen@.contains((#[trigger] views[i])@),
    decreases count,
{
    if count == 0 {
        ViewSeen::new()
    } else {
        let tracked prior = join_views(views, count - 1);
        let tracked next = *views.tracked_borrow(count - 1);
        let tracked joined = prior.join(next);
        ThreadView::join_contains(prior@, next@);
        assert forall|i: int| 0 <= i < count implies joined@.contains((#[trigger] views[i])@) by {
            if i < count - 1 {
                ThreadView::contains_trans(joined@, prior@, views[i]@);
            }
        }
        joined
    }
}

impl<T, P: Role, S: SlotStorage<T>> PartitionedProducer<T, P, S> {
    pub closed spec fn acquired_views(&self) -> Map<int, ViewSeen> { self._views.0@ }

    pub closed spec fn checkout_view(&self) -> ThreadView { self._views.1@@ }

    /// The producing thread may pass its acquired releases to a consumer.
    pub proof fn borrow_checkout_view(tracked &self) -> (tracked view: ViewSeen)
        ensures view@ == self.checkout_view(),
    {
        *self._views.1.borrow()
    }

    pub(super) proof fn expose_views(&self)
        ensures
            self.acquired_views() == self._views.0@,
            self.checkout_view() == self._views.1@@,
    {}

    pub open spec fn checked_out(&self) -> bool {
        let handles = self.producer_partitions();
        let views = self.acquired_views();
        &&& self.live_producers_ready()
        &&& forall|i: int| #![trigger handles[i]] #![trigger views.dom().contains(i)] 0 <= i < handles.len() ==>
            views.dom().contains(i) && self.checkout_view().contains(views[i]@)
                && (P::MULTI ==> handles[i].shared_handle())
                && (!P::MULTI ==> handles[i].droppable(views[i]@))
    }
}

impl<T, C: Role, S: SlotStorage<T>> PartitionedConsumer<T, C, S> {
    pub closed spec fn acquired_views(&self) -> Map<int, ViewSeen> { self._views.0@ }

    pub closed spec fn checkout_view(&self) -> ThreadView { self._views.1@@ }

    /// Recover the view acquired while checking out this group of readers.
    pub proof fn borrow_checkout_view(tracked &self) -> (tracked view: ViewSeen)
        ensures view@ == self.checkout_view(),
    {
        *self._views.1.borrow()
    }

    pub(super) proof fn expose_views(&self)
        ensures
            self.acquired_views() == self._views.0@,
            self.checkout_view() == self._views.1@@,
    {}

    pub(super) broadcast proof fn acquired_views_spec(&self)
        ensures #[trigger] self.acquired_views() == self._views.0@,
    {}

    pub(super) broadcast proof fn checkout_view_spec(&self)
        ensures #[trigger] self.checkout_view() == self._views.1@@,
    {}

    pub open spec fn handles_ready(&self) -> bool {
        let handles = self.consumer_partitions();
        let views = self.acquired_views();
        &&& self.live_consumers_ready()
        &&& forall|i: int| #![trigger handles[i]] #![trigger views.dom().contains(i)] 0 <= i < handles.len() ==>
            views.dom().contains(i) && self.checkout_view().contains(views[i]@)
                && (C::MULTI ==> handles[i].shared_handle()
                    && (handles[i].spsc_ready() || handles[i].mp_ready()))
                && (!C::MULTI ==> handles[i].droppable(views[i]@))
    }

    pub open spec fn checked_out(&self) -> bool {
        &&& self.handles_ready()
        &&& forall |i: int| C::MULTI && 0 <= i < self.consumer_partitions().len()
            ==> (#[trigger] self.consumer_partitions()[i]).permits_shared(None)
    }

    /// The rights are linear. A clone may use this map, but cannot recreate it.
    pub open spec fn reserved(&self, idle: Map<int, McIdle>) -> bool {
        &&& C::MULTI
        &&& self.handles_ready()
        &&& forall |i: int| #[trigger] idle.contains_key(i) == (0 <= i < self.consumer_partitions().len())
        &&& forall |i: int| 0 <= i < self.consumer_partitions().len() ==>
            (#[trigger] self.consumer_partitions()[i]).reserved_consumption(idle[i])
    }
}

/// The partitions' stored parameters: the ring's slot count and the recycler's pool limit.
pub closed spec fn queue_parameters<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: Queue<T, P, C, S>,
) -> (usize, usize) {
    (queue.configured_ring_slots(), queue.pool_limit())
}

/// The slot count a requested chunk size is stored as.
pub closed spec fn stored_slots(chunk_size: usize) -> usize {
    rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }) as usize
}

/// Two queues never hold the first-chunk custody of the same chunk, so a new queue's custody
/// differs from every earlier partition's.
proof fn births_differ<T, S: SlotStorage<T>>(
    tracked births: &mut Map<int, GrowingStart<T, S>>,
    tracked fresh: &GrowingStart<T, S>,
    count: int,
)
    requires
        0 <= count,
        fresh.identity.valid(),
        forall|k: int| 0 <= k < count ==> #[trigger] old(births).dom().contains(k)
            && old(births)[k].identity.valid(),
    ensures
        *final(births) == *old(births),
        forall|k: int| 0 <= k < count ==> (#[trigger] final(births)[k]).identity.id() != fresh.identity.id(),
    decreases count,
{
    if 0 < count {
        assert(old(births).dom().contains(count - 1));
        assert forall|k: int| 0 <= k < count - 1 implies
            #[trigger] births.dom().contains(k) && births[k].identity.valid() by {
            assert(old(births).dom().contains(k));
        };
        births_differ(births, fresh, count - 1);
        let tracked mut held = births.tracked_remove(count - 1);
        held.identity.distinct(&fresh.identity);
        births.tracked_insert(count - 1, held);
        assert(*births =~= *old(births));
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

    pub proof fn partition_ready(tracked &self, i: int)
        requires 0 <= i < self.configured().len(),
        ensures
            P::MULTI ==> self.configured()[i].mp_ready(),
            !P::MULTI ==> self.configured()[i].spsc_ready(),
    {
        use_type_invariant(self);
    }

    /// Every partition stores `chunk_size` rounded up to a power of two (at least two slots) and
    /// `max_pooled_chunks` as its pool limit.
    pub open spec fn has_parameters(&self, chunk_size: usize, max_pooled_chunks: usize) -> bool {
        forall|i: int| 0 <= i < self.configured().len() ==>
            queue_parameters(#[trigger] self.configured()[i]) == (stored_slots(chunk_size), max_pooled_chunks)
    }

    spec fn distinct_cores(queues: Seq<Queue<T, P, C, S>>) -> bool {
        forall|i: int, j: int| 0 <= i < j < queues.len() ==>
            (#[trigger] queues[i]).arc() != (#[trigger] queues[j]).arc()
    }

    /// Every partition's role flags accept a first checkout from a thread that has seen nothing,
    /// and every partition is an active unbounded SPSC or live-MP queue.
    #[verifier::type_invariant]
    spec fn partitions_ready(&self) -> bool {
        &&& Self::distinct_cores(self.queues@)
        &&& forall|i: int| 0 <= i < self.queues@.len() ==> {
            &&& (#[trigger] self.queues@[i]).producer_checkout_ready(ThreadView::empty())
            &&& self.queues@[i].consumer_checkout_ready(ThreadView::empty())
            &&& self.queues@[i].requested_bounded_capacity().is_none()
            &&& (!P::MULTI ==> self.queues@[i].spsc_ready())
            &&& (P::MULTI ==> self.queues@[i].mp_ready())
        }
    }

    pub open spec fn shared_consumption(&self) -> bool {
        forall |i: int| 0 <= i < self.configured().len() ==> (#[trigger] self.configured()[i]).shared_consumption()
    }

    pub open spec fn reserved(&self, idle: Map<int, McIdle>) -> bool {
        &&& C::MULTI
        &&& forall |i: int| #[trigger] idle.contains_key(i) == (0 <= i < self.configured().len())
        &&& forall |i: int| 0 <= i < self.configured().len() ==>
            (#[trigger] self.configured()[i]).reserved_consumption(idle[i])
    }

    pub proof fn bind_reservation(&self, group: &PartitionedConsumer<T, C, S>, idle: Map<int, McIdle>)
        requires
            self.reserved(idle),
            group.handles_ready(),
            group.consumer_partitions().len() == self.configured().len(),
            forall |i: int| #![trigger group.consumer_partitions()[i]] 0 <= i < self.configured().len() ==>
                self.configured()[i].issued_consumer(&group.consumer_partitions()[i]),
        ensures group.reserved(idle),
    {
        assert forall |i: int| 0 <= i < self.configured().len() implies
            (#[trigger] group.consumer_partitions()[i]).reserved_consumption(idle[i]) by {
            self.configured()[i].consumer_reservation(&group.consumer_partitions()[i], idle[i]);
        }
    }

    fn with_pool_born(
        partitions: usize,
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> ((queue, births): BornPartitionedQueue<T, P, C, S>)
        requires
            partitions > 0,
            Queue::<T, P, C, S>::supported_pool_limit(max_pooled_chunks),
        ensures
            queue.configured().len() == partitions,
            queue.has_parameters(chunk_size, max_pooled_chunks),
            queue.configured().no_duplicates(),
            queue.shared_consumption(),
            forall|i: int| #[trigger] births@.contains_key(i) <==> 0 <= i < partitions,
            forall|i: int| 0 <= i < partitions ==>
                (#[trigger] queue.configured()[i]).starts_growing(max_pooled_chunks, births@[i]),
    {
        assert!(partitions > 0, "partitions must be positive");
        let mut queues = Vec::with_capacity(partitions);
        let tracked mut births = Map::<int, ErasedGrowingStart<T, S>>::tracked_empty();
        while queues.len() < partitions
            invariant
                queues@.len() <= partitions,
                queues@.no_duplicates(),
                Self::distinct_cores(queues@),
                Queue::<T, P, C, S>::supported_pool_limit(max_pooled_chunks),
                forall|i: int| 0 <= i < queues@.len() ==>
                    queue_parameters(#[trigger] queues@[i]) == (stored_slots(chunk_size), max_pooled_chunks),
                forall|i: int| 0 <= i < queues@.len() ==> {
                    &&& (#[trigger] queues@[i]).producer_checkout_ready(ThreadView::empty())
                    &&& queues@[i].consumer_checkout_ready(ThreadView::empty())
                    &&& queues@[i].shared_consumption()
                    &&& queues@[i].requested_bounded_capacity().is_none()
                    &&& (!P::MULTI ==> queues@[i].spsc_ready())
                    &&& (P::MULTI ==> queues@[i].mp_ready())
                },
                forall|k: int| 0 <= k < queues@.len() <==> #[trigger] births.dom().contains(k),
                forall|k: int| 0 <= k < queues@.len() ==> {
                    &&& (#[trigger] births[k]).identity.valid()
                    &&& births[k].identity.id() == queues@[k].arc().identity()
                    &&& queues@[k].starts_growing(max_pooled_chunks, births[k])
                },
            decreases partitions - queues@.len(),
        {
            let ghost prior = queues@;
            let (queue, Tracked(birth)) = Queue::<T, P, C, S>::born_checked(chunk_size, max_pooled_chunks);
            proof {
                births_differ(&mut births, &birth, prior.len() as int);
                assert forall|k: int| 0 <= k < prior.len() implies (#[trigger] prior[k]).arc() != queue.arc() by {
                    assert(births[k].identity.id() == prior[k].arc().identity());
                    assert(births[k].identity.id() != birth.identity.id());
                }
                assert(!prior.contains(queue));
                assert(Self::distinct_cores(prior.push(queue)));
                births.tracked_insert(prior.len() as int, birth);
            }
            queues.push(queue);
            proof { assert(prior.push(queue).no_duplicates()); }
        }
        (Self { queues }, Tracked(births))
    }

    pub open spec fn initial_handles_match(
        &self,
        producer: PartitionedProducer<T, P, S>,
        consumer: PartitionedConsumer<T, C, S>,
        histories: InitialHistories<T, P, C, S>,
    ) -> bool {
        &&& self.initial_structure(producer, consumer, histories)
        &&& consumer.checked_out()
    }

    pub open spec fn initial_structure(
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
        &&& producer.checked_out()
        &&& producers == producer.live_producers()
        &&& forall|i: int| #![trigger producers[i]] 0 <= i < producers.len() && !P::MULTI ==> {
            &&& producers[i].spsc_ticket() == 0
            &&& producers[i].spsc_registry() == consumers[i].spsc_registry()
        }
        &&& consumers == consumer.live_consumers()
        &&& forall|i: int| #![trigger consumers[i]] 0 <= i < consumers.len() && !C::MULTI ==> {
            &&& P::MULTI ==> consumers[i].mp_consumed() == 0
                && consumers[i].mp_attached_at(consumer.acquired_views()[i]@)
            &&& !P::MULTI ==> consumers[i].spsc_ticket() == 0
                && consumers[i].spsc_attached_at(consumer.acquired_views()[i]@)
        }
        &&& consumers.no_duplicates()
        &&& consumer.handles_ready()
        &&& forall|i: int| #![trigger producers[i]] 0 <= i < producers.len() ==>
            self.configured()[i].issued_producer(&producers[i])
        &&& forall|i: int| #![trigger consumers[i]] 0 <= i < consumers.len() ==>
            self.configured()[i].issued_consumer(&consumers[i])
        &&& produced.matches(producer.dispatch_identity(), producers)
        &&& consumed.matches(consumer.dispatch_identity(), consumers)
        &&& produced.events().len() == 0
        &&& consumed.events().len() == 0
    }

    /// Each reservation comes from the same construction as its queue and consumer.
    pub open spec fn initial_checkout(
        &self,
        producer: PartitionedProducer<T, P, S>,
        consumer: PartitionedConsumer<T, C, S>,
        histories: InitialHistories<T, P, C, S>,
        reserve: bool,
        idle: Option<Map<int, McIdle>>,
    ) -> bool {
        &&& self.shared_consumption() == !reserve
        &&& self.initial_structure(producer, consumer, histories)
        &&& (!reserve ==> self.initial_handles_match(producer, consumer, histories))
        &&& idle.is_some() == reserve
        &&& (idle matches Some(rights) ==> {
            &&& self.reserved(rights)
            &&& consumer.reserved(rights)
            &&& forall |i: int| 0 <= i < self.configured().len() ==>
                (#[trigger] rights[i]).published() == 0 && !self.configured()[i].shared_consumption()
        })
    }

    fn initial_handles(
        partitions: usize,
        chunk_size: usize,
        max_pooled_chunks: usize,
        Ghost(reserve): Ghost<bool>,
    ) -> ((roles, histories, births, idles): InitialQueue<T, P, C, S>)
        requires
            partitions > 0,
            reserve ==> C::MULTI,
            Queue::<T, P, C, S>::supported_pool_limit(max_pooled_chunks),
        ensures
            roles.0.configured().len() == partitions,
            roles.0.has_parameters(chunk_size, max_pooled_chunks),
            roles.0.configured().no_duplicates(),
            roles.0.initial_checkout(roles.1, roles.2, histories@, reserve, idles@),
            forall|i: int| #[trigger] births@.contains_key(i) <==> 0 <= i < partitions,
            forall|i: int| 0 <= i < partitions ==>
                (#[trigger] roles.0.configured()[i]).starts_growing(max_pooled_chunks, births@[i]),
    {
        assert!(partitions > 0, "partitions must be positive");
        let mut queues = Vec::with_capacity(partitions);
        let mut producers = Vec::with_capacity(partitions);
        let mut consumers = Vec::with_capacity(partitions);
        let tracked mut producer_views = Map::<int, ViewSeen>::tracked_empty();
        let tracked mut consumer_views = Map::<int, ViewSeen>::tracked_empty();
        let tracked mut rights = Map::<int, McIdle>::tracked_empty();
        let tracked mut births = Map::<int, ErasedGrowingStart<T, S>>::tracked_empty();
        while queues.len() < partitions
            invariant
                queues@.len() <= partitions,
                reserve ==> C::MULTI,
                forall |i: int| #[trigger] rights.contains_key(i) == (reserve && 0 <= i < queues@.len()),
                forall |i: int| reserve && 0 <= i < queues@.len() ==> {
                    &&& (#[trigger] queues@[i]).reserved_consumption(rights[i])
                    &&& consumers@[i].reserved_consumption(rights[i])
                    &&& rights[i].published() == 0
                },
                queues@.no_duplicates(),
                Self::distinct_cores(queues@),
                queues@.len() == producers@.len() == consumers@.len(),
                Queue::<T, P, C, S>::supported_pool_limit(max_pooled_chunks),
                forall|i: int| 0 <= i < queues@.len() ==>
                    queue_parameters(#[trigger] queues@[i]) == (stored_slots(chunk_size), max_pooled_chunks),
                forall|i: int| 0 <= i < queues@.len() ==> {
                    &&& (#[trigger] queues@[i]).producer_checkout_ready(ThreadView::empty())
                    &&& queues@[i].consumer_checkout_ready(ThreadView::empty())
                    &&& queues@[i].shared_consumption() == !reserve
                    &&& queues@[i].requested_bounded_capacity().is_none()
                    &&& (!P::MULTI ==> queues@[i].spsc_ready())
                    &&& (P::MULTI ==> queues@[i].mp_ready())
                },
                forall|i: int| #![trigger producers@[i]] 0 <= i < producers@.len() && !P::MULTI ==> {
                    &&& producers@[i].spsc_ticket() == 0
                    &&& producers@[i].spsc_registry() == consumers@[i].spsc_registry()
                },
                forall|i: int| #![trigger producers@[i]] #![trigger producer_views.dom().contains(i)]
                    0 <= i < producers@.len() ==>
                        producer_views.dom().contains(i)
                        && producers@[i].requested_bounded_capacity().is_none()
                        && (!P::MULTI ==> producers@[i].droppable(producer_views[i]@)
                            && producers@[i].spsc_attached_at(producer_views[i]@)),
                forall|i: int| #![trigger producers@[i]] 0 <= i < queues@.len() ==>
                    queues@[i].issued_producer(&producers@[i]),
                forall|i: int| #![trigger consumers@[i]] #![trigger consumer_views.dom().contains(i)]
                    0 <= i < consumers@.len() ==>
                        consumer_views.dom().contains(i)
                        && consumers@[i].requested_bounded_capacity().is_none()
                        && (!C::MULTI ==> consumers@[i].droppable(consumer_views[i]@)
                            && (consumers@[i].spsc_attached_at(consumer_views[i]@)
                                || consumers@[i].mp_attached_at(consumer_views[i]@))),
                forall|i: int| #![trigger consumers@[i]] 0 <= i < consumers@.len() && !C::MULTI ==> {
                    &&& P::MULTI ==> consumers@[i].mp_consumed() == 0
                        && consumers@[i].mp_attached_at(consumer_views[i]@)
                    &&& !P::MULTI ==> consumers@[i].spsc_ticket() == 0
                        && consumers@[i].spsc_attached_at(consumer_views[i]@)
                },
                forall|i: int| #![trigger consumers@[i]] 0 <= i < queues@.len() ==>
                    queues@[i].issued_consumer(&consumers@[i]),
                forall|k: int| 0 <= k < queues@.len() <==> #[trigger] births.dom().contains(k),
                forall|k: int| 0 <= k < queues@.len() ==> {
                    &&& (#[trigger] births[k]).identity.valid()
                    &&& births[k].identity.id() == queues@[k].arc().identity()
                    &&& queues@[k].starts_growing(max_pooled_chunks, births[k])
                },
            decreases partitions - queues@.len(),
        {
            let ghost prior = queues@;
            let (queue, producer, consumer, Tracked(birth), Tracked(written), Tracked(read), Tracked(idle)) =
                Queue::<T, P, C, S>::born_checked_with_handles(chunk_size, max_pooled_chunks, Ghost(reserve));
            proof {
                births_differ(&mut births, &birth, prior.len() as int);
                assert forall|k: int| 0 <= k < prior.len() implies (#[trigger] prior[k]).arc() != queue.arc() by {
                    assert(births[k].identity.id() == prior[k].arc().identity());
                    assert(births[k].identity.id() != birth.identity.id());
                }
                assert(!prior.contains(queue));
                assert(Self::distinct_cores(prior.push(queue)));
                births.tracked_insert(prior.len() as int, birth);
            }
            proof {
                if reserve {
                    rights.tracked_insert(prior.len() as int, idle.tracked_unwrap());
                }
                producer_views.tracked_insert(prior.len() as int, written);
                consumer_views.tracked_insert(prior.len() as int, read);
            }
            queues.push(queue);
            producers.push(producer);
            consumers.push(consumer);
            proof { assert(prior.push(queue).no_duplicates()); }
        }
        let queue = Self { queues };
        let (_, producer, Tracked(produced)) = queue.pack_producer(producers, Tracked(producer_views));
        let (_, consumer, Tracked(consumed)) = queue.pack_consumer(consumers, Tracked(consumer_views));
        proof {
            if reserve {
                assert(!queue.configured()[0].shared_consumption());
                assert(queue.reserved(rights));
                queue.bind_reservation(&consumer, rights);
                assert forall |i: int| 0 <= i < queue.configured().len() implies
                    (#[trigger] rights[i]).published() == 0 && !queue.configured()[i].shared_consumption() by {
                    assert(queue.queues@[i].reserved_consumption(rights[i]));
                }
            }
        }
        let tracked idles = if reserve { Some(rights) } else { None };
        ((queue, producer, consumer), Tracked((produced, consumed)), Tracked(births), Tracked(idles))
    }

    /// A producer for every partition. For a single producer, this takes every partition's role.
    fn create_producer<A: ProducerCheckout<T, P, C, S>>(
        &self,
    ) -> ((complete, producer, history, refusal): IssuedProducer<T, P, S>)
        ensures
            complete == (producer.producer_partitions().len() == self.configured().len()),
            producer.checked_out(),
            A::infallible() ==> complete,
            producer.producer_partitions().len() <= self.configured().len(),
            history@.matches(producer.dispatch_identity(), producer.producer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates(),
            forall|i: int| #![trigger producer.producer_partitions()[i]]
                0 <= i < producer.producer_partitions().len() ==>
                    self.configured()[i].issued_producer(&producer.producer_partitions()[i]),
            !complete ==> (refusal@ matches Some(refused)
                && refused.partition() == producer.producer_partitions().len()
                && refused.partition() < self.configured().len()
                && refused.refuses_producer(self.configured()[refused.partition()])),
    {
        proof { use_type_invariant(self); }
        let ghost configured = self.configured();
        let len = self.queues.len();
        let mut producers = Vec::<Producer<T, P, S>>::with_capacity(len);
        let tracked mut views = Map::<int, ViewSeen>::tracked_empty();
        while producers.len() < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                producers@.len() <= len,
                forall|i: int| #![trigger producers@[i]] #![trigger views.dom().contains(i)]
                    0 <= i < producers@.len() ==>
                        views.dom().contains(i)
                        && producers@[i].requested_bounded_capacity().is_none()
                        && (!P::MULTI ==> producers@[i].droppable(views[i]@)
                            && producers@[i].spsc_attached_at(views[i]@)),
                forall|i: int| 0 <= i < configured.len() ==> {
                    &&& (#[trigger] configured[i]).producer_checkout_ready(ThreadView::empty())
                    &&& configured[i].consumer_checkout_ready(ThreadView::empty())
                    &&& configured[i].requested_bounded_capacity().is_none()
                    &&& (!P::MULTI ==> configured[i].spsc_ready())
                    &&& (P::MULTI ==> configured[i].mp_ready())
                },
                forall|i: int| #![trigger producers@[i]] 0 <= i < producers@.len() ==>
                    configured[i].issued_producer(&producers@[i]),
            decreases len - producers@.len(),
        {
            let (handle, Tracked(refused), Tracked(seen)) = A::checkout(&self.queues[producers.len()]);
            if handle.is_none() {
                let ghost taken = producers@.len() as int;
                let tracked refusal = if refused is Some {
                    Some(PartitionRefusal { refused: refused.tracked_unwrap(), partition: taken, after: seen@ })
                } else {
                    None
                };
                let (complete, packed, history) = self.pack_producer(producers, Tracked(views));
                return (complete, packed, history, Tracked(refusal));
            }
            proof { views.tracked_insert(producers@.len() as int, seen); }
            producers.push(handle.unwrap());
        }
        let (complete, packed, history) = self.pack_producer(producers, Tracked(views));
        (complete, packed, history, Tracked(None))
    }

    fn pack_producer(
        &self,
        producers: Vec<Producer<T, P, S>>,
        Tracked(views): Tracked<Map<int, ViewSeen>>,
    ) -> ((complete, producer, history): PackedProducer<T, P, S>)
        requires
            producers@.len() <= self.configured().len(),
            forall|i: int| #![trigger producers@[i]] #![trigger views.dom().contains(i)]
                0 <= i < producers@.len() ==>
                    views.dom().contains(i)
                    && producers@[i].requested_bounded_capacity().is_none()
                    && (!P::MULTI ==> producers@[i].droppable(views[i]@)
                        && producers@[i].spsc_attached_at(views[i]@)),
            forall|i: int| #![trigger producers@[i]] 0 <= i < producers@.len() ==>
                self.configured()[i].issued_producer(&producers@[i]),
        ensures
            complete == (producer.producer_partitions().len() == self.configured().len()),
            producer.checked_out(),
            producer.producer_partitions() == producers@,
            producer.live_producers() == producers@,
            history@.matches(producer.dispatch_identity(), producer.producer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates(),
    {
        proof { use_type_invariant(self); }
        let ghost configured = self.configured();
        let complete = producers.len() == self.queues.len();
        let tracked history = DispatchHistory::issue(DispatchIssuer { _private: () }, producers@);
        let tracked joined = join_views(&views, producers@.len() as int);
        let ghost initial = producers@;
        let result = PartitionedProducer {
            producers,
            _identity: Ghost(history.owner()),
            _views: (Ghost(views), Tracked(joined)),
            _initial: Ghost(initial),
        };
        proof {
            result.producer_view();
            result.expose_views();
            assert forall|i: int| 0 <= i < result.producers@.len() implies {
                &&& (#[trigger] result.producers@[i]).same_handle_as(&result._initial@[i])
                &&& result.producers@[i].requested_bounded_capacity().is_none()
                &&& result._initial@[i].requested_bounded_capacity().is_none()
                &&& (P::MULTI ==> result.producers@[i] == result._initial@[i])
                &&& (!P::MULTI ==> result.producers@[i].spsc_attached_at(result._views.1@@))
            } by {
                result.producers@[i].same_handle_refl();
                if !P::MULTI {
                    result.producers@[i].spsc_attached_later(views[i]@, joined@);
                }
            };
            assert forall|i: int| 0 <= i < result.producer_partitions().len() && P::MULTI implies
                (#[trigger] result.producer_partitions()[i]).shared_handle() by {
                configured[i].producer_origin(&result.producer_partitions()[i]);
            }
            if configured.no_duplicates() {
                assert forall|i: int, j: int| 0 <= i < j < result.producer_partitions().len() implies
                    #[trigger] result.producer_partitions()[i] != #[trigger] result.producer_partitions()[j] by {
                    configured[i].producer_origin(&result.producer_partitions()[i]);
                    configured[j].producer_origin(&result.producer_partitions()[j]);
                    assert(configured[i].arc() != configured[j].arc());
                }
            }
        }
        (complete, result, Tracked(history))
    }

    /// A consumer for every partition. For a single consumer, this takes every partition's role.
    fn create_consumer<A: ConsumerCheckout<T, P, C, S>>(
        &self,
    ) -> ((complete, consumer, history, refusal): IssuedConsumer<T, C, S>)
        ensures
            complete == (consumer.consumer_partitions().len() == self.configured().len()),
            consumer.handles_ready(),
            !C::MULTI || self.shared_consumption() ==> consumer.checked_out(),
            A::infallible() ==> complete,
            consumer.consumer_partitions().len() <= self.configured().len(),
            history@.matches(consumer.dispatch_identity(), consumer.consumer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates(),
            forall|i: int| #![trigger consumer.consumer_partitions()[i]]
                0 <= i < consumer.consumer_partitions().len() ==>
                    self.configured()[i].issued_consumer(&consumer.consumer_partitions()[i]),
            !complete ==> (refusal@ matches Some(refused)
                && refused.partition() == consumer.consumer_partitions().len()
                && refused.partition() < self.configured().len()
                && refused.refuses_consumer(self.configured()[refused.partition()])),
    {
        proof { use_type_invariant(self); }
        let ghost configured = self.configured();
        let len = self.queues.len();
        let mut consumers = Vec::<Consumer<T, C, S>>::with_capacity(len);
        let tracked mut views = Map::<int, ViewSeen>::tracked_empty();
        while consumers.len() < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                consumers@.len() <= len,
                forall|i: int| #![trigger consumers@[i]] #![trigger views.dom().contains(i)]
                    0 <= i < consumers@.len() ==>
                        views.dom().contains(i)
                        && consumers@[i].requested_bounded_capacity().is_none()
                        && (!C::MULTI ==> consumers@[i].droppable(views[i]@)
                            && (consumers@[i].spsc_attached_at(views[i]@)
                                || consumers@[i].mp_attached_at(views[i]@))),
                forall|i: int| 0 <= i < configured.len() ==> {
                    &&& (#[trigger] configured[i]).producer_checkout_ready(ThreadView::empty())
                    &&& configured[i].consumer_checkout_ready(ThreadView::empty())
                    &&& configured[i].requested_bounded_capacity().is_none()
                    &&& (!P::MULTI ==> configured[i].spsc_ready())
                    &&& (P::MULTI ==> configured[i].mp_ready())
                },
                forall|i: int| #![trigger consumers@[i]] 0 <= i < consumers@.len() ==>
                    configured[i].issued_consumer(&consumers@[i]),
            decreases len - consumers@.len(),
        {
            let (handle, Tracked(refused), Tracked(seen)) = A::checkout(&self.queues[consumers.len()]);
            if handle.is_none() {
                let ghost taken = consumers@.len() as int;
                let tracked refusal = if refused is Some {
                    Some(PartitionRefusal { refused: refused.tracked_unwrap(), partition: taken, after: seen@ })
                } else {
                    None
                };
                let (complete, packed, history) = self.pack_consumer(consumers, Tracked(views));
                return (complete, packed, history, Tracked(refusal));
            }
            proof { views.tracked_insert(consumers@.len() as int, seen); }
            consumers.push(handle.unwrap());
        }
        let (complete, packed, history) = self.pack_consumer(consumers, Tracked(views));
        (complete, packed, history, Tracked(None))
    }

    fn pack_consumer(
        &self,
        consumers: Vec<Consumer<T, C, S>>,
        Tracked(views): Tracked<Map<int, ViewSeen>>,
    ) -> ((complete, consumer, history): PackedConsumer<T, C, S>)
        requires
            consumers@.len() <= self.configured().len(),
            forall|i: int| #![trigger consumers@[i]] #![trigger views.dom().contains(i)]
                0 <= i < consumers@.len() ==>
                    views.dom().contains(i)
                    && consumers@[i].requested_bounded_capacity().is_none()
                    && (!C::MULTI ==> consumers@[i].droppable(views[i]@)
                        && (consumers@[i].spsc_attached_at(views[i]@)
                            || consumers@[i].mp_attached_at(views[i]@))),
            forall|i: int| #![trigger consumers@[i]] 0 <= i < consumers@.len() ==>
                self.configured()[i].issued_consumer(&consumers@[i]),
        ensures
            complete == (consumer.consumer_partitions().len() == self.configured().len()),
            consumer.handles_ready(),
            !C::MULTI || self.shared_consumption() ==> consumer.checked_out(),
            consumer.live_consumers() == consumers@,
            consumer.acquired_views() == views,
            consumer.consumer_partitions() == consumers@,
            history@.matches(consumer.dispatch_identity(), consumer.consumer_partitions()),
            history@.events().len() == 0,
            self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates(),
    {
        proof { use_type_invariant(self); }
        let ghost configured = self.configured();
        let complete = consumers.len() == self.queues.len();
        let tracked history = DispatchHistory::issue(DispatchIssuer { _private: () }, consumers@);
        let tracked joined = join_views(&views, consumers@.len() as int);
        let ghost initial = consumers@;
        let result = PartitionedConsumer {
            consumers,
            _identity: Ghost(history.owner()),
            _views: (Ghost(views), Tracked(joined)),
            _initial: Ghost(initial),
        };
        proof {
            result.consumer_view();
            result.expose_views();
            assert forall|i: int| 0 <= i < result.consumers@.len() implies {
                &&& (#[trigger] result.consumers@[i]).same_handle_as(&result._initial@[i])
                &&& result.consumers@[i].requested_bounded_capacity().is_none()
                &&& result._initial@[i].requested_bounded_capacity().is_none()
                &&& (C::MULTI ==> result.consumers@[i] == result._initial@[i])
                &&& (!C::MULTI ==> (result.consumers@[i].spsc_attached_at(result._views.1@@)
                    || result.consumers@[i].mp_attached_at(result._views.1@@)))
            } by {
                result.consumers@[i].same_handle_refl();
                if !C::MULTI {
                    if result.consumers@[i].spsc_attached_at(views[i]@) {
                        result.consumers@[i].spsc_attached_later(views[i]@, joined@);
                    } else {
                        result.consumers@[i].mp_attached_later(views[i]@, joined@);
                    }
                }
            };
            assert forall|i: int| 0 <= i < result.consumer_partitions().len() && C::MULTI implies
                (#[trigger] result.consumer_partitions()[i]).shared_handle()
                    && (self.shared_consumption() ==> result.consumer_partitions()[i].permits_shared(None))
                    && (result.consumer_partitions()[i].spsc_ready() || result.consumer_partitions()[i].mp_ready()) by {
                if P::MULTI {
                    result.consumer_partitions()[i].bind_mp_ready_from_queue(&configured[i]);
                } else {
                    result.consumer_partitions()[i].bind_spsc_ready_from_queue(&configured[i]);
                }
                configured[i].issued_consumer_shared(&result.consumer_partitions()[i]);
            }
            if configured.no_duplicates() {
                assert forall|i: int, j: int| 0 <= i < j < result.consumer_partitions().len() implies
                    #[trigger] result.consumer_partitions()[i] != #[trigger] result.consumer_partitions()[j] by {
                    configured[i].consumer_origin(&result.consumer_partitions()[i]);
                    configured[j].consumer_origin(&result.consumer_partitions()[j]);
                    assert(configured[i].arc() != configured[j].arc());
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
        ensures
            IteratorSpec::obeys_prophetic_iter_laws(&iter),
            IteratorSpec::remaining(&iter) == self.configured().as_ref(),
            IteratorSpec::remaining(&iter).len() == self.configured().len(),
            IteratorSpec::produces(&iter) == Seq::new(self.configured().len(), |_i: int| true),
            IteratorSpec::decrease(&iter) is Some,
    {
        self.queues.as_slice().iter()
    }

    #[inline]
    pub fn partitions(&self) -> (partitions: usize)
        ensures partitions == self.configured().len(),
    {
        self.queues.len()
    }

    pub open spec fn size_target_ready(
        &self, index: usize, bound: Option<&IdleSize>, before: ThreadView,
    ) -> bool {
        bound matches Some(idle) ==> index < self.configured().len() ==> {
            &&& self.configured()[index as int].size_ready(*idle, before)
            &&& self.configured()[index as int].within_size_range(*idle)
        }
    }

    /// Idle evidence is optional. A supplied map must cover all possible visits.
    pub open spec fn sizes_ready(&self, bounds: &Map<int, IdleSize>, before: ThreadView) -> bool {
        forall |i: int| 0 <= i < self.configured().len() ==> {
            &&& #[trigger] bounds.contains_key(i)
            &&& self.configured()[i].size_ready(bounds[i], before)
            &&& self.configured()[i].within_size_range(bounds[i])
        }
    }

    pub open spec fn sampled_position(
        &self, reads: Seq<(SizeObservation, ThreadView)>, before: ThreadView,
        bounds: Option<&Map<int, IdleSize>>, i: int,
    ) -> bool {
        let (sample, seen) = reads[i];
        let prior = if i == 0 { before } else { reads[i-1].1 };
        &&& self.configured()[i].sampled_size(sample, prior, seen)
        &&& seen.contains(prior)
        &&& bounds matches Some(idles) ==> {
            &&& idles.contains_key(i)
            &&& sample.positions(idles[i])
            &&& sample.count() == idles[i].count()
        }
    }

    /// Each head is loaded in the view from the previous tail. A query
    /// can stop before the end of the table on the first nonempty result.
    pub open spec fn sampled_positions(
        &self, reads: Seq<(SizeObservation, ThreadView)>, before: ThreadView, after: ThreadView,
        bounds: Option<&Map<int, IdleSize>>,
    ) -> bool {
        &&& reads.len() <= self.configured().len()
        &&& after.contains(before)
        &&& after == if reads.len() == 0 { before } else { reads.last().1 }
        &&& forall |i: int|
            #![trigger reads[i].0.count()]
            #![trigger self.sampled_position(reads, before, bounds, i)]
            0 <= i < reads.len() ==> self.sampled_position(reads, before, bounds, i)
    }

    proof fn extend_samples(
        &self, reads: Seq<(SizeObservation, ThreadView)>, sample: SizeObservation,
        before: ThreadView, prior: ThreadView, after: ThreadView, bounds: Option<&Map<int, IdleSize>>,
    )
        requires
            self.sampled_positions(reads, before, prior, bounds),
            reads.len() < self.configured().len(),
            self.configured()[reads.len() as int].sampled_size(sample, prior, after),
            after.contains(prior),
            bounds matches Some(idles) ==> {
                &&& idles.contains_key(reads.len() as int)
                &&& sample.positions(idles[reads.len() as int])
                &&& sample.count() == idles[reads.len() as int].count()
            },
        ensures
            self.sampled_positions(reads.push((sample, after)), before, after, bounds),
    {
        ThreadView::contains_trans(after, prior, before);
        let next = reads.push((sample, after));
        assert(next.last() == (sample, after));
        assert forall |i: int| 0 <= i < next.len() implies
            #[trigger] self.sampled_position(next, before, bounds, i) by {
            if i < reads.len() {
                assert(next[i].0.count() == reads[i].0.count());
                assert(self.sampled_position(reads, before, bounds, i));
            }
        }
        assert(self.sampled_positions(next, before, after, bounds));
    }

    #[inline]
    fn total_size(
        &self, Tracked(view): Tracked<&mut ViewSeen>, Tracked(bounds): Tracked<Option<&Map<int, IdleSize>>>,
    ) -> ((total, observations, reads): PartitionSamples<Queue<T, P, C, S>, u64>)
        requires bounds matches Some(idles) ==> self.sizes_ready(idles, old(view)@),
        ensures
            sampled_total(self.configured(), observations@, total),
            self.sampled_positions(reads@, old(view)@, final(view)@, bounds),
            observations@.len() == reads@.len(),
            forall |i: int| 0 <= i < observations@.len() ==>
                (#[trigger] observations@[i]).1 == reads@[i].0.count(),
    {
        proof {
            use_type_invariant(self);
            ThreadView::contains_refl(view@);
        }
        let len = self.queues.len();
        let ghost configured = self.configured();
        let ghost mut observations = Seq::<(Queue<T, P, C, S>, u64)>::empty();
        let ghost mut reads = Seq::<(SizeObservation, ThreadView)>::empty();
        let mut index = 0;
        let mut total = 0u64;
        while index < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                index == observations.len() == reads.len() <= len,
                sample_prefix(configured, observations),
                bounds matches Some(idles) ==> self.sizes_ready(idles, old(view)@),
                self.sampled_positions(reads, old(view)@, view@, bounds),
                forall |i: int| 0 <= i < observations.len() ==>
                    (#[trigger] observations[i]).1 == reads[i].0.count(),
                total as nat == min_sample_sum(observations),
                forall|i: int| 0 <= i < configured.len() ==>
                    (#[trigger] configured[i]).spsc_ready() || configured[i].mp_ready(),
            decreases len - index,
        {
            let ghost prior = view@;
            let tracked bound = match bounds {
                Some(idles) => {
                    assert(idles.contains_key(index as int));
                    assert(configured[index as int].within_size_range(idles[index as int]));
                    let tracked held = idles.tracked_borrow(index as int);
                    configured[index as int].size_ready_later(*held, old(view)@, prior);
                    Some(held)
                },
                None => None,
            };
            let (size, Ghost(observation), Ghost(sample)) = queue_size(
                &self.queues[index], Tracked(&mut *view), Tracked(bound),
            );
            total = total.saturating_add(size);
            proof {
                let prefix = observations;
                observations = observations.push(observation);
                assert(observations.drop_last() =~= prefix);
                if let Some(idles) = bounds {
                    assert(idles.contains_key(index as int));
                    assert(configured[index as int].within_size_range(idles[index as int]));
                    assert(sample.in_range(idles[index as int].count()));
                }
                self.extend_samples(reads, sample, old(view)@, prior, view@, bounds);
                reads = reads.push((sample, view@));
            }
            index += 1;
        }
        (total, Ghost(observations), Ghost(reads))
    }

    #[inline]
    fn all_empty(
        &self, Tracked(view): Tracked<&mut ViewSeen>, Tracked(bounds): Tracked<Option<&Map<int, IdleSize>>>,
    ) -> ((empty, observations, reads): PartitionSamples<Queue<T, P, C, S>, bool>)
        requires bounds matches Some(idles) ==> self.sizes_ready(idles, old(view)@),
        ensures
            sampled_empty(self.configured(), observations@, empty),
            self.sampled_positions(reads@, old(view)@, final(view)@, bounds),
            observations@.len() == reads@.len(),
            forall |i: int| 0 <= i < observations@.len() ==>
                (#[trigger] observations@[i]).1 == (reads@[i].0.count() == 0),
            bounds matches Some(idles) ==> empty == (forall |i: int| 0 <= i < self.configured().len()
                ==> (#[trigger] idles[i]).count() == 0),
    {
        proof {
            use_type_invariant(self);
            ThreadView::contains_refl(view@);
        }
        let len = self.queues.len();
        let ghost configured = self.configured();
        let ghost mut observations = Seq::<(Queue<T, P, C, S>, bool)>::empty();
        let ghost mut reads = Seq::<(SizeObservation, ThreadView)>::empty();
        let mut index = 0;
        while index < len
            invariant
                len == configured.len(),
                configured == self.configured(),
                index == observations.len() == reads.len() <= len,
                sample_prefix(configured, observations),
                bounds matches Some(idles) ==> self.sizes_ready(idles, old(view)@),
                self.sampled_positions(reads, old(view)@, view@, bounds),
                forall |i: int| 0 <= i < observations.len() ==>
                    (#[trigger] observations[i]).1 == (reads[i].0.count() == 0),
                forall|i: int| 0 <= i < observations.len() ==> (#[trigger] observations[i]).1,
                forall|i: int| 0 <= i < configured.len() ==>
                    (#[trigger] configured[i]).spsc_ready() || configured[i].mp_ready(),
            decreases len - index,
        {
            let ghost prior = view@;
            let tracked bound = match bounds {
                Some(idles) => {
                    assert(idles.contains_key(index as int));
                    assert(configured[index as int].within_size_range(idles[index as int]));
                    let tracked held = idles.tracked_borrow(index as int);
                    configured[index as int].size_ready_later(*held, old(view)@, prior);
                    Some(held)
                },
                None => None,
            };
            let (empty, Ghost(observation), Ghost(sample)) = queue_is_empty(
                &self.queues[index], Tracked(&mut *view), Tracked(bound),
            );
            proof {
                let prefix = observations;
                observations = observations.push(observation);
                assert(observations.drop_last() =~= prefix);
                if let Some(idles) = bounds {
                    assert(idles.contains_key(index as int));
                    assert(configured[index as int].within_size_range(idles[index as int]));
                    assert(sample.in_range(idles[index as int].count()));
                }
                self.extend_samples(reads, sample, old(view)@, prior, view@, bounds);
                reads = reads.push((sample, view@));
            }
            if !empty {
                proof {
                    if let Some(idles) = bounds {
                        assert(idles[index as int].count() > 0);
                    }
                }
                return (false, Ghost(observations), Ghost(reads));
            }
            index += 1;
        }
        proof {
            if let Some(idles) = bounds {
                assert forall |i: int| 0 <= i < configured.len() implies (#[trigger] idles[i]).count() == 0 by {
                    assert(observations[i].1);
                }
            }
        }
        (true, Ghost(observations), Ghost(reads))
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
type PartitionSamples<P, R> = (R, Ghost<Seq<(P, R)>>, Ghost<Seq<(SizeObservation, ThreadView)>>);

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    pub open spec fn within_size_range(&self, bound: IdleSize) -> bool {
        self.requested_bounded_capacity().is_some() || 2 * bound.count() <= i64::MAX
            || 2 * bound.count() < 0x1_0000_0000_0000_0000int - 2 * (self.configured_ring_slots() as int - 1)
                && 2 * bound.count() < 0x1_0000_0000_0000_0000int
    }
}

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

verus! {
pub open spec fn size_value(count: u64) -> u64 { count }
pub open spec fn empty_value(count: u64) -> bool { count == 0 }
}

macro_rules! partition_sample {
    ($inner:ident, $public:ident, $measure:ident, $project:ident, $visit:ident, $output:ty, $doc:literal) => {
        verus! {
        impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
            pub open spec fn $visit(
                &self, index: usize, value: Option<$output>, sample: Option<SizeObservation>,
                bound: Option<&IdleSize>, before: &ViewSeen, after: &ViewSeen,
            ) -> bool {
                &&& after@.contains(before@)
                &&& sample.is_some() == value.is_some()
                &&& value.is_none() ==> *after == *before
                &&& sample matches Some(reading) ==> {
                    &&& self.configured()[index as int].sampled_size(reading, before@, after@)
                    &&& value == Some($project(reading.count()))
                    &&& bound matches Some(idle) ==>
                        reading.positions(*idle) && reading.count() == idle.count()
                }
            }

            #[inline]
            fn $inner(
                &self, index: usize, Tracked(view): Tracked<&mut ViewSeen>, Tracked(bound): Tracked<Option<&IdleSize>>,
            ) -> ((value, observation, sample): (
                Option<$output>, Ghost<PartitionSample<Queue<T, P, C, S>, $output>>, Ghost<Option<SizeObservation>>,
            ))
                requires self.size_target_ready(index, bound, old(view)@),
                ensures
                    sampled_partition(self.configured(), index, value, observation@),
                    self.$visit(index, value, sample@, bound, old(view), final(view)),
            {
                proof {
                    use_type_invariant(self);
                    ThreadView::contains_refl(view@);
                }
                let Some(queue) = self.partition(index) else {
                    return (None, Ghost(None), Ghost(None));
                };
                let (value, Ghost(observation), Ghost(sample)) = $measure(queue, Tracked(view), Tracked(bound));
                (Some(value), Ghost(Some(observation)), Ghost(Some(sample)))
            }
        }
        } // verus!

        #[verus_verify]
        impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
            #[doc = $doc]
            #[verus_spec(value =>
                with Tracked(view): Tracked<&mut ViewSeen>, Tracked(bound): Tracked<Option<&IdleSize>>
                    -> out: (Ghost<PartitionSample<Queue<T, P, C, S>, $output>>, Ghost<Option<SizeObservation>>)
                requires self.size_target_ready(index, bound, old(view)@),
                ensures
                    sampled_partition(self.configured(), index, value, out.0@),
                    self.$visit(index, value, out.1@, bound, old(view), final(view)),
                opens_invariants any
            )]
            #[inline]
            pub fn $public(&self, index: usize) -> Option<$output> {
                let (value, _observation, _sample) = self.$inner(
                    index, verus_exec_expr! { Tracked(view) }, verus_exec_expr! { Tracked(bound) },
                );
                proof_with! { |= (_observation, _sample) }
                value
            }
        }
    }
}

partition_sample!(
    size_in,
    size,
    queue_size,
    size_value,
    targeted_size,
    u64,
    "Reserved slots in one partition, or `None` if the index is out of bounds."
);
partition_sample!(
    empty_in,
    is_empty_partition,
    queue_is_empty,
    empty_value,
    targeted_empty,
    bool,
    "Whether a partition is empty, or `None` if the index is out of bounds."
);

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    /// One partition whose chunks hold `chunk_size` slots rounded up to a power of two (at least
    /// two, at most `2^30`), with no chunk pooling.
    #[verus_spec(queue =>
        with -> births: Tracked<Map<int, GrowingStart<T, S>>>
        ensures
            queue.configured().len() == 1,
            queue.has_parameters(chunk_size, 0),
            queue.configured().no_duplicates(),
            queue.shared_consumption(),
            forall|i: int| #[trigger] births@.contains_key(i) <==> 0 <= i < 1,
            forall|i: int| 0 <= i < 1 ==>
                (#[trigger] queue.configured()[i]).starts_growing(0, births@[i]),
    )]
    pub fn new(chunk_size: usize) -> Self {
        proof! { Queue::<T, P, C, S>::no_pooling_supported(); }
        let (queue, _births) = Self::with_pool_born(1, chunk_size, 0);
        proof_with! { |= _births }
        queue
    }

    /// `partitions` partitions, without chunk pooling. Chunk sizes are rounded as in [`Self::new`].
    #[verus_spec(queue =>
        with -> births: Tracked<Map<int, GrowingStart<T, S>>>
        requires partitions > 0,
        ensures
            queue.configured().len() == partitions,
            queue.has_parameters(chunk_size, 0),
            queue.configured().no_duplicates(),
            queue.shared_consumption(),
            forall|i: int| #[trigger] births@.contains_key(i) <==> 0 <= i < partitions,
            forall|i: int| 0 <= i < partitions ==>
                (#[trigger] queue.configured()[i]).starts_growing(0, births@[i]),
    )]
    pub fn with_partitions(partitions: usize, chunk_size: usize) -> Self {
        proof! { Queue::<T, P, C, S>::no_pooling_supported(); }
        let (queue, _births) = Self::with_pool_born(partitions, chunk_size, 0);
        proof_with! { |= _births }
        queue
    }

    /// `partitions` partitions, each keeping up to `max_pooled_chunks` retired chunks for reuse.
    /// Chunk sizes are rounded as in [`Self::new`].
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero or rounding `max_pooled_chunks` up to a power of two
    /// would overflow, such as with `usize::MAX`.
    #[verus_spec(queue =>
        with -> births: Tracked<Map<int, GrowingStart<T, S>>>
        requires
            partitions > 0,
            Queue::<T, P, C, S>::supported_pool_limit(max_pooled_chunks),
        ensures
            queue.configured().len() == partitions,
            queue.has_parameters(chunk_size, max_pooled_chunks),
            queue.configured().no_duplicates(),
            queue.shared_consumption(),
            forall|i: int| #[trigger] births@.contains_key(i) <==> 0 <= i < partitions,
            forall|i: int| 0 <= i < partitions ==>
                (#[trigger] queue.configured()[i]).starts_growing(max_pooled_chunks, births@[i]),
    )]
    pub fn with_pool(partitions: usize, chunk_size: usize, max_pooled_chunks: usize) -> Self {
        let (queue, _births) = Self::with_pool_born(partitions, chunk_size, max_pooled_chunks);
        proof_with! { |= _births }
        queue
    }

    /// Creates partitions with chunk pooling and issues their initial handles. Chunk sizes are
    /// rounded as in [`Self::new`].
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero or rounding `max_pooled_chunks` up to a power of two
    /// would overflow, such as with `usize::MAX`. The partition, handle, chunk, and pool storage
    /// allocations must each fit within `isize::MAX` bytes.
    #[verus_spec(roles =>
        with Ghost(reserve): Ghost<bool> -> histories: (
            Tracked<InitialHistories<T, P, C, S>>, Tracked<Map<int, GrowingStart<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
        )
        requires reserve ==> C::MULTI, partitions > 0, Queue::<T, P, C, S>::supported_pool_limit(max_pooled_chunks),
        ensures
            roles.0.configured().len() == partitions,
            roles.0.has_parameters(chunk_size, max_pooled_chunks),
            roles.0.configured().no_duplicates(),
            roles.0.initial_checkout(roles.1, roles.2, histories.0@, reserve, histories.2@),
            forall|i: int| #[trigger] histories.1@.contains_key(i) <==> 0 <= i < partitions,
            forall|i: int| 0 <= i < partitions ==>
                (#[trigger] roles.0.configured()[i]).starts_growing(max_pooled_chunks, histories.1@[i]),
    )]
    pub fn with_pool_and_handles(
        partitions: usize,
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> InitialHandles<T, P, C, S> {
        let (roles, _histories, _births, _idles) = Self::initial_handles(
            partitions,
            chunk_size,
            max_pooled_chunks,
            verus_exec_expr! { Ghost(reserve) },
        );
        proof_with! { |= (_histories, _births, _idles) }
        roles
    }

    /// Creates partitions with no chunk pooling and issues their initial handles.
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero or a partition, handle, or chunk storage allocation
    /// exceeds `isize::MAX` bytes.
    #[verus_spec(roles =>
        with Ghost(reserve): Ghost<bool> -> histories: (
            Tracked<InitialHistories<T, P, C, S>>, Tracked<Map<int, GrowingStart<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
        )
        requires reserve ==> C::MULTI, partitions > 0,
        ensures
            roles.0.configured().len() == partitions,
            roles.0.has_parameters(chunk_size, 0),
            roles.0.configured().no_duplicates(),
            roles.0.initial_checkout(roles.1, roles.2, histories.0@, reserve, histories.2@),
            forall|i: int| #[trigger] histories.1@.contains_key(i) <==> 0 <= i < partitions,
            forall|i: int| 0 <= i < partitions ==>
                (#[trigger] roles.0.configured()[i]).starts_growing(0, histories.1@[i]),
    )]
    pub fn with_partitions_and_handles(
        partitions: usize,
        chunk_size: usize,
    ) -> InitialHandles<T, P, C, S> {
        proof! { Queue::<T, P, C, S>::no_pooling_supported(); }
        let (roles, _histories, _births, _idles) = Self::initial_handles(
            partitions,
            chunk_size,
            0,
            verus_exec_expr! { Ghost(reserve) },
        );
        proof_with! { |= (_histories, _births, _idles) }
        roles
    }

    /// Creates one partition and issues its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    #[verus_spec(roles =>
        with Ghost(reserve): Ghost<bool> -> histories: (
            Tracked<InitialHistories<T, P, C, S>>, Tracked<Map<int, GrowingStart<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
        )
        requires reserve ==> C::MULTI,
        ensures
            roles.0.configured().len() == 1,
            roles.0.has_parameters(chunk_size, 0),
            roles.0.configured().no_duplicates(),
            roles.0.initial_checkout(roles.1, roles.2, histories.0@, reserve, histories.2@),
            forall|i: int| #[trigger] histories.1@.contains_key(i) <==> 0 <= i < 1,
            forall|i: int| 0 <= i < 1 ==>
                (#[trigger] roles.0.configured()[i]).starts_growing(0, histories.1@[i]),
    )]
    pub fn new_with_handles(chunk_size: usize) -> InitialHandles<T, P, C, S> {
        proof! { Queue::<T, P, C, S>::no_pooling_supported(); }
        let (roles, _histories, _births, _idles) =
            Self::initial_handles(1, chunk_size, 0, verus_exec_expr! { Ghost(reserve) });
        proof_with! { |= (_histories, _births, _idles) }
        roles
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> PartitionedQueue<T, Multi, C, S> {
    /// A producer for every partition.
    #[verus_spec(producer =>
        with -> history: Tracked<DispatchHistory<Producer<T, Multi, S>, T>>
        ensures
            producer.checked_out(),
            producer.producer_partitions().len() == self.configured().len(),
            self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates(),
            forall|i: int| #![trigger producer.producer_partitions()[i]] 0 <= i < self.configured().len() ==>
                self.configured()[i].issued_producer(&producer.producer_partitions()[i]),
            history@.matches(producer.dispatch_identity(), producer.producer_partitions()),
            history@.events().len() == 0,
    )]
    pub fn producer(&self) -> PartitionedProducer<T, Multi, S> {
        let (_, producer, _history, _) = self.create_producer::<MultiCheckout>();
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
            consumer.handles_ready(),
            self.shared_consumption() ==> consumer.checked_out(),
            consumer.consumer_partitions().len() == self.configured().len(),
            self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates(),
            forall|i: int| #![trigger consumer.consumer_partitions()[i]] 0 <= i < self.configured().len() ==>
                self.configured()[i].issued_consumer(&consumer.consumer_partitions()[i]),
            history@.matches(consumer.dispatch_identity(), consumer.consumer_partitions()),
            history@.events().len() == 0,
    )]
    pub fn consumer(&self) -> PartitionedConsumer<T, Multi, S> {
        let (_, consumer, _history, _) = self.create_consumer::<MultiCheckout>();
        proof_with! { |= _history }
        consumer
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> PartitionedQueue<T, Single, C, S> {
    /// Takes every partition's single producer, or releases the acquired prefix if a role is held.
    #[verus_spec(result =>
        with -> held: (Tracked<Option<DispatchHistory<Producer<T, Single, S>, T>>>, Tracked<Option<PartitionRefusal>>)
        ensures
            result.is_some() == held.0@.is_some(),
            result.is_none() ==> (held.1@ matches Some(refused)
                && 0 <= refused.partition() < self.configured().len()
                && refused.refuses_producer(self.configured()[refused.partition()])),
            result.is_some() ==> {
                let producer = result.unwrap();
                &&& producer.checked_out()
                &&& producer.producer_partitions().len() == self.configured().len()
                &&& (self.configured().no_duplicates() ==> producer.producer_partitions().no_duplicates())
                &&& forall|i: int| #![trigger producer.producer_partitions()[i]] 0 <= i < self.configured().len() ==>
                    self.configured()[i].issued_producer(&producer.producer_partitions()[i])
                &&& held.0@.unwrap().matches(producer.dispatch_identity(), producer.producer_partitions())
                &&& held.0@.unwrap().events().len() == 0
            },
    )]
    pub fn try_producer(&self) -> Option<PartitionedProducer<T, Single, S>> {
        let (complete, producer, _history, _refusal) = self.create_producer::<SingleCheckout>();
        proof! { assert(producer.checked_out()); }
        let _held = verus_exec_expr! {{
            (Tracked(if complete { Some(_history.get()) } else { None }), _refusal)
        }};
        proof_with! { |= _held }
        if complete { Some(producer) } else { None }
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> PartitionedQueue<T, P, Single, S> {
    /// Takes every partition's single consumer, or releases the acquired prefix if a role is held.
    #[verus_spec(result =>
        with -> held: (Tracked<Option<DispatchHistory<Consumer<T, Single, S>, T>>>, Tracked<Option<PartitionRefusal>>)
        ensures
            result.is_some() == held.0@.is_some(),
            result.is_none() ==> (held.1@ matches Some(refused)
                && 0 <= refused.partition() < self.configured().len()
                && refused.refuses_consumer(self.configured()[refused.partition()])),
            result.is_some() ==> {
                let consumer = result.unwrap();
                &&& consumer.checked_out()
                &&& consumer.consumer_partitions().len() == self.configured().len()
                &&& (self.configured().no_duplicates() ==> consumer.consumer_partitions().no_duplicates())
                &&& forall|i: int| #![trigger consumer.consumer_partitions()[i]] 0 <= i < self.configured().len() ==>
                    self.configured()[i].issued_consumer(&consumer.consumer_partitions()[i])
                &&& held.0@.unwrap().matches(consumer.dispatch_identity(), consumer.consumer_partitions())
                &&& held.0@.unwrap().events().len() == 0
            },
    )]
    pub fn try_consumer(&self) -> Option<PartitionedConsumer<T, Single, S>> {
        let (complete, consumer, _history, _refusal) = self.create_consumer::<SingleCheckout>();
        proof! {
            Single::requires_exclusive_ownership();
            assert(consumer.checked_out());
        }
        let _held = verus_exec_expr! {{
            (Tracked(if complete { Some(_history.get()) } else { None }), _refusal)
        }};
        proof_with! { |= _held }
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
        let capacity = self.queues[0].max_pooled_chunks();
        proof_decl! { let ghost first = self.configured()[0]; }
        proof_with! { |= Ghost((first, capacity)) }
        capacity
    }

    /// Sums the partition size estimates, saturating at `u64::MAX`.
    /// The count is exact at rest up to that limit when each partition is within its
    /// [idle-size bounds](Queue::size_long). Concurrent visits sample each partition separately.
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(bounds): Tracked<Option<&Map<int, IdleSize>>>
            -> sampled: (Ghost<Seq<(Queue<T, P, C, S>, u64)>>, Ghost<Seq<(SizeObservation, ThreadView)>>)
        requires bounds matches Some(idles) ==> self.sizes_ready(idles, old(view)@),
        ensures
            sampled_total(self.configured(), sampled.0@, total),
            self.sampled_positions(sampled.1@, old(view)@, final(view)@, bounds),
            sampled.0@.len() == sampled.1@.len(),
            forall |i: int| 0 <= i < sampled.0@.len() ==>
                (#[trigger] sampled.0@[i]).1 == sampled.1@[i].0.count(),
        opens_invariants any
    )]
    pub fn size_long(&self) -> u64 {
        let (total, _observations, _reads) = self.total_size(
            verus_exec_expr! { Tracked(view) },
            verus_exec_expr! { Tracked(bounds) },
        );
        proof_with! { |= (_observations, _reads) }
        total
    }

    /// Reports whether every partition's size estimate was zero when sampled.
    /// The samples can come from different times during concurrent activity.
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(bounds): Tracked<Option<&Map<int, IdleSize>>>
            -> sampled: (Ghost<Seq<(Queue<T, P, C, S>, bool)>>, Ghost<Seq<(SizeObservation, ThreadView)>>)
        requires bounds matches Some(idles) ==> self.sizes_ready(idles, old(view)@),
        ensures
            sampled_empty(self.configured(), sampled.0@, empty),
            self.sampled_positions(sampled.1@, old(view)@, final(view)@, bounds),
            sampled.0@.len() == sampled.1@.len(),
            forall |i: int| 0 <= i < sampled.0@.len() ==>
                (#[trigger] sampled.0@[i]).1 == (sampled.1@[i].0.count() == 0),
            bounds matches Some(idles) ==> empty == (forall |i: int| 0 <= i < self.configured().len()
                ==> (#[trigger] idles[i]).count() == 0),
        opens_invariants any
    )]
    pub fn is_empty(&self) -> bool {
        let (empty, _observations, _reads) = self.all_empty(
            verus_exec_expr! { Tracked(view) },
            verus_exec_expr! { Tracked(bounds) },
        );
        proof_with! { |= (_observations, _reads) }
        empty
    }
}
