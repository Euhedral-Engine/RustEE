// verus: proven
//! Public queue and handle representations with the actual shared Core.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod batch_state;
mod bounded_consume;
mod bounded_offer;
mod bounded_peek;
mod handle_assembly;
mod mpmc_ops;
mod multi_producer;
mod role_drop;
pub(in crate::queues::queue) mod single_consumer;
mod single_producer;
mod spsc_drain;

use crate::queues::consumer_claim::{McClaimAttempt, McIdle};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use batch_state::McBatchState;
pub(in crate::queues) use multi_producer::MpSinkAttachment;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use multi_producer::session::MpSinkAttachment as RawMpSinkAttachment;
#[cfg(verus_keep_ghost)]
pub(in crate::queues::queue) use multi_producer::session::{
    append_mp_dequeue_map, head_bound_order_in_core,
};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use multi_producer::session::{wrap_mp_batch, wrap_mp_dequeue_map};
#[cfg(verus_keep_ghost)]
pub use multi_producer::{
    MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpDequeue, MpFillReceipt,
    MpHeadObservation, MpLiveSession, MpObserverShare, MpOfferReceipt,
};
pub use single_consumer::SpscRollback;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use single_consumer::wrap_dequeue_map;
#[cfg(verus_keep_ghost)]
pub use single_consumer::{
    SpscConsumeTrace, SpscDequeue, SpscDrainTrace, SpscEmptyFront, SpscInspectTrace, SpscPeek,
};
#[cfg(verus_keep_ghost)]
pub use single_producer::SpscEnqueue;

#[cfg(verus_keep_ghost)]
use super::sink::TransferBound;
use super::{Core, SlotStorage, TaggedSlot};
use crate::queues::chunk::ReceiverFront;
use crate::queues::chunk::spsc_ops_types::SpscActiveFront as ErasedSpscActiveFront;
use crate::queues::consumer_claim::{Checkout, ConsumerRight, FlagReleased};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{FlagRefused, belongs_to, claim_namespace};
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::GrowingStart;
use crate::queues::erased_queue_types::ErasedMpActiveFront;
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::ConsumerHeadTok;
#[cfg(verus_keep_ghost)]
use crate::queues::{IdleSize, SizeObservation};
use crate::queues::{SpscEnqueueMap, WriterLease};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::marker::PhantomData;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;

pub(super) mod sealed {
    use vstd::prelude::*;

    verus! { pub trait Sealed {} }
}

verus! {

/// Whether a queue side is used by one thread or many.
pub trait Role: sealed::Sealed {
    const MULTI: bool;
}

/// At most one handle exists at a time and its operations take `&mut self`.
pub struct Single;
/// Handles are cloneable and may be used from many threads at once.
pub struct Multi;

impl sealed::Sealed for Single {}
impl sealed::Sealed for Multi {}
impl Role for Single {
    const MULTI: bool = false;
}
impl Role for Multi {
    const MULTI: bool = true;
}

impl Single {
    /// Instantiates the exclusive-role constant in a checked caller.
    pub proof fn requires_exclusive_ownership()
        ensures !Single::MULTI,
    {}
}

pub(in crate::queues) proof fn single_requires_exclusive_ownership()
    ensures !Single::MULTI,
{
    Single::requires_exclusive_ownership();
}

pub(in crate::queues) proof fn multi_is_multi()
    ensures Multi::MULTI,
{}

impl Multi {
    /// Instantiates the shared-role constant in a checked caller.
    pub proof fn permits_shared_ownership()
        ensures Multi::MULTI,
    {}
}

pub(in crate::queues) proof fn multi_permits_shared_ownership()
    ensures Multi::MULTI,
{
    Multi::permits_shared_ownership();
}

/// An unbounded or bounded FIFO queue, generic over its producer and consumer roles and slot
/// storage.
/// When its last handle drops, cleanup contains individual item destructor panics and continues
/// across the remaining items and chunks.
///
/// Multi-producer reservation and resize proofs require less than one full counter cycle between each
/// tail or epoch write actually observed and a dependent compare-and-exchange. A full cycle spans
/// `2^63` item positions. The condition applies per observation regardless of elapsed time, throughput,
/// or total queue lifetime. At a successful epoch renewal, the logical epoch must be at or ahead
/// of the observed head by strictly less than one full cycle. That distance includes any head
/// progress the producer has yet to observe.
///
/// For a bounded full check, the observed head must be less than `2^63 - capacity` item positions
/// ahead of the observed tail.
///
/// Unbounded queues have no configured item cap. The counter conditions have no runtime
/// enforcement. Safe-API behavior outside them remains unresolved.
///
/// The shared Core keeps the tail, consumer head, and producer epoch in that order in
/// separate 128-byte groups.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct Queue<T, P: Role, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) core: Arc<Core<T, S>>,
    #[allow(dead_code, reason = "only the checkout proof borrows this permission")]
    pub(super) checkout: Tracked<Option<Checkout>>,
    pub(super) roles: PhantomData<(P, C)>,
}

/// The producing side of a [`Queue`].
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct Producer<T, P: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) core: Arc<Core<T, S>>,
    pub(super) role: PhantomData<P>,
    #[allow(dead_code, reason = "linear role ownership is erased from the native handle")]
    pub(super) custody: Tracked<Option<RoleRight>>,
    #[allow(dead_code, reason = "physical writer custody is erased from the native handle")]
    pub(super) writer: Tracked<Option<WriterLease>>,
    #[allow(dead_code, reason = "published SPSC receipts are erased from the native handle")]
    pub(super) enqueues: Tracked<SpscEnqueueMap<T, S>>,
    #[allow(dead_code, reason = "attached multi-producer sink state is erased from the native handle")]
    pub(super) mp_sink: Tracked<Option<MpSinkAttachment<T, S>>>,
}

/// The consuming side of a [`Queue`].
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct Consumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) core: Arc<Core<T, S>>,
    pub(super) role: PhantomData<C>,
    #[allow(dead_code, reason = "linear role ownership is erased from the native handle")]
    pub(super) custody: Tracked<Option<RoleRight>>,
    #[allow(dead_code, reason = "physical reader custody is erased from the native handle")]
    pub(super) reader: Tracked<Option<ReaderLease>>,
    #[allow(dead_code, reason = "compact front ownership is erased from the native handle")]
    pub(super) front: Tracked<Option<ReceiverFront<S>>>,
    #[allow(dead_code, reason = "single-consumer thread view is erased from the native handle")]
    pub(super) single_view: Tracked<Option<ViewSeen>>,
    #[allow(dead_code, reason = "active SPSC consumer front custody is erased from the native handle")]
    pub(super) spsc_active: Tracked<Option<ErasedSpscActiveFront<T, S>>>,
    #[allow(dead_code, reason = "active live-MP consumer front custody is erased from the native handle")]
    pub(super) mp_active: Tracked<Option<ErasedMpActiveFront<T, S>>>,
}

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    #[cfg(verus_keep_ghost)]
    pub closed spec fn size_ready(&self, idle: IdleSize, before: ThreadView) -> bool {
        self.arc().size_ready(idle, before)
    }

    #[cfg(verus_keep_ghost)]
    pub closed spec fn sampled_size(&self, obs: SizeObservation, before: ThreadView, after: ThreadView) -> bool {
        self.arc().sampled_size(obs, before, after)
    }

    #[cfg(verus_keep_ghost)]
    pub(in crate::queues) proof fn expose_size(&self)
        ensures
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
            forall |idle: IdleSize, before: ThreadView|
                #[trigger] self.size_ready(idle, before) == self.arc().size_ready(idle, before),
            forall |obs: SizeObservation, before: ThreadView, after: ThreadView|
                #[trigger] self.sampled_size(obs, before, after) == self.arc().sampled_size(obs, before, after),
    {}

    #[verifier::type_invariant]
    pub(in crate::queues::queue) open spec fn queue_protocol_wf(&self) -> bool {
        &&& C::MULTI ==> self.core.has_mc_consumer_protocol()
        &&& !C::MULTI ==> self.core.without_mc_reader_enrollment()
    }

    pub(in crate::queues) proof fn expose_mc_protocol(tracked &self)
        requires C::MULTI,
        ensures self.arc().has_mc_consumer_protocol(),
    {
        use_type_invariant(self);
    }

    pub(in crate::queues) proof fn expose_single_protocol(tracked &self)
        requires !C::MULTI,
        ensures self.arc().without_mc_reader_enrollment(),
    {
        use_type_invariant(self);
    }

    pub(super) proof fn bind_queue_fields(&self)
        ensures
            self.max_consume_batch_spec() == self.arc().batch_limit(),
            self.queue_id() == self.arc().claim_flag(),
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
            self.has_shared_checkout() == self.shared_checkout(),
    {}

    pub(in crate::queues) closed spec fn arc(&self) -> Arc<Core<T, S>> { self.core }

    pub closed spec fn queue_id(&self) -> Loc { self.arc().claim_flag() }

    pub closed spec fn issued_producer(&self, handle: &Producer<T, P, S>) -> bool {
        &&& handle.arc() == self.arc()
        &&& if P::MULTI { handle.shared_handle() } else { self.producer_here(handle) }
    }

    pub(in crate::queues) proof fn producer_origin(&self, handle: &Producer<T, P, S>)
        ensures
            self.issued_producer(handle) == (
                handle.arc() == self.arc() &&
                (if P::MULTI { handle.shared_handle() } else { self.producer_here(handle) })
            ),
            handle.arc() == self.arc() ==> handle.queue_id() == self.queue_id(),
    {}

    pub proof fn issued_producer_shared(&self, handle: &Producer<T, P, S>)
        requires P::MULTI, self.issued_producer(handle),
        ensures handle.shared_handle(),
    {}

    pub closed spec fn shared_consumption(&self) -> bool {
        self.arc().shared_consumption()
    }

    pub closed spec fn reserved_consumption(&self, idle: McIdle) -> bool {
        self.arc().reserved_consumption(idle)
    }

    pub(in crate::queues) proof fn expose_consumption(&self)
        ensures
            self.shared_consumption() == self.arc().shared_consumption(),
            forall |token: McIdle| #[trigger] self.reserved_consumption(token)
                == self.arc().reserved_consumption(token),
    {}

    pub proof fn consumer_reservation(&self, handle: &Consumer<T, C, S>, idle: McIdle)
        requires self.issued_consumer(handle), self.reserved_consumption(idle),
        ensures handle.reserved_consumption(idle),
    {}

    pub closed spec fn issued_consumer(&self, handle: &Consumer<T, C, S>) -> bool {
        &&& handle.arc() == self.arc()
        &&& if C::MULTI { handle.shared_handle() } else { self.consumer_here(handle) }
    }

    pub(in crate::queues) proof fn consumer_origin(&self, handle: &Consumer<T, C, S>)
        ensures
            self.issued_consumer(handle) == (
                handle.arc() == self.arc() &&
                (if C::MULTI { handle.shared_handle() } else { self.consumer_here(handle) })
            ),
            handle.arc() == self.arc() ==> handle.queue_id() == self.queue_id(),
    {}

    pub proof fn issued_consumer_shared(&self, handle: &Consumer<T, C, S>)
        requires C::MULTI, self.issued_consumer(handle),
        ensures
            handle.shared_handle(),
            self.shared_consumption() == handle.permits_shared(None),
    {}

    /// Two handles issued by this queue use the same checkout and release history.
    pub proof fn issued_consumer_permissions(
        &self, first: &Consumer<T, C, S>, other: &Consumer<T, C, S>,
    )
        requires self.issued_consumer(first), self.issued_consumer(other),
        ensures
            C::MULTI ==> first.same_handle_as(other),
            forall |extra: Option<&Checkout>|
                #![trigger first.permits_shared(extra)]
                #![trigger other.permits_shared(extra)]
                first.permits_shared(extra) == other.permits_shared(extra),
            forall |idle: McIdle|
                #![trigger first.reserved_consumption(idle)]
                #![trigger other.reserved_consumption(idle)]
                first.reserved_consumption(idle) == other.reserved_consumption(idle),
    {}

    #[cfg(verus_keep_ghost)]
    proof fn size_writer<'a>(
        &self, tracked producer: &'a Producer<T, P, S>, view: ThreadView,
    ) -> (tracked writer: &'a crate::queues::WriterState)
        requires self.issued_producer(producer), producer.spsc_attached_at(view),
        ensures
            writer.writer().id() == self.arc().spsc_writer_id(),
            writer.valid(), view.contains(writer.writer()@.seen),
            producer.spsc_ticket() == writer.writer()@.end,
    {
        producer.bind_custody();
        assert(self.arc().writer_enrolled(self.arc().spsc_writer_id()));
        let tracked wlease = producer.writer.borrow().tracked_borrow();
        let ghost wflag = self.arc().role_fields().producer_flag();
        wlease.valid_progress(wflag.id(), producer.carried().unwrap().stamp());
        let tracked writer = wlease.borrow_progress();
        let ghost seen = writer.writer()@.seen;
        let ghost base = seen.join(writer.startup());
        ThreadView::join_contains(seen, writer.startup());
        if let Some(park) = writer.cursor_park() {
            if let Some((stashed, _)) = park@ {
                ThreadView::join_contains(base, stashed);
            }
        }
        ThreadView::contains_refl(base);
        ThreadView::contains_trans(writer.required_view(), base, seen);
        ThreadView::contains_trans(view, writer.required_view(), seen);
        writer
    }

    /// The single writer cannot advance, and the reserved checkout
    /// prevents any consumer from moving the published head.
    #[cfg(verus_keep_ghost)]
    pub proof fn spmc_idle_size<'a>(
        tracked &self,
        tracked producer: &'a Producer<T, P, S>,
        consumer: &Consumer<T, C, S>,
        tracked checkout: &'a McIdle,
        view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            !P::MULTI && C::MULTI, self.spsc_ready(),
            self.issued_producer(producer), self.issued_consumer(consumer),
            producer.spsc_attached_at(view), consumer.reserved_consumption(*checkout),
            view.contains(checkout.seen()), checkout.published() <= producer.spsc_ticket(),
        ensures
            idle.head_ticket() == checkout.published(),
            idle.tail_ticket() == producer.spsc_ticket(),
            idle.count() == producer.spsc_ticket() - checkout.published(),
            self.size_ready(idle, view),
            producer.size_ready(idle, view),
            consumer.size_ready(idle, view),
    {
        self.bind_spsc_ready();
        let tracked writer = self.size_writer(producer, view);
        let tracked idle = IdleSize {
            checkout: Some(checkout),
            reader: None, writer: Some(writer),
            active: None, consumed: None, last: None, cycle: None,
            first: checkout.published(), end: writer.writer()@.end, ready: view,
        };
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// Both handles are borrowed until the last measurement using this bound.
    #[cfg(verus_keep_ghost)]
    pub proof fn spsc_idle_size<'a>(
        tracked &self,
        tracked producer: &'a Producer<T, P, S>,
        tracked consumer: &'a Consumer<T, C, S>,
        view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            !P::MULTI && !C::MULTI,
            self.issued_producer(producer), self.issued_consumer(consumer),
            producer.spsc_attached_at(view), consumer.spsc_attached_at(view),
            consumer.spsc_ticket() <= producer.spsc_ticket(),
        ensures
            idle.head_ticket() == consumer.spsc_ticket(),
            idle.tail_ticket() == producer.spsc_ticket(),
            idle.count() == producer.spsc_ticket() - consumer.spsc_ticket(),
            self.size_ready(idle, view),
            producer.size_ready(idle, view),
            consumer.size_ready(idle, view),
    {
        self.bind_arc();
        producer.bind_custody();
        consumer.bind_custody();
        consumer.expose_spsc_attached(view);
        let ghost rid = self.arc().spsc_reader_id();
        self.arc().without_mc_excludes_mc_enrolled(rid);
        assert(self.arc().reader_enrolled(rid));
        let tracked writer = self.size_writer(producer, view);
        let tracked lease = consumer.reader.borrow().tracked_borrow();
        let ghost flag = self.arc().role_fields().consumer_flag();
        let tracked reader = lease.borrow_physical(flag.id(), consumer.carried().unwrap().stamp());
        let tracked idle = IdleSize {
            checkout: None,
            reader: Some(reader), writer: Some(writer),
            active: None, consumed: None, last: None, cycle: None,
            first: reader@.published, end: writer.writer()@.end, ready: view,
        };
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// A later Acquire can use the same borrowed idle positions.
    #[cfg(verus_keep_ghost)]
    pub proof fn size_ready_later(&self, idle: IdleSize, before: ThreadView, after: ThreadView)
        requires self.size_ready(idle, before), after.contains(before),
        ensures self.size_ready(idle, after),
    {
        ThreadView::contains_trans(after, before, idle.ready);
    }

    /// Identify the queue and the window used by this producer's sample.
    #[cfg(verus_keep_ghost)]
    pub proof fn producer_sample(
        &self, handle: &Producer<T, P, S>,
        sample: SizeObservation, before: ThreadView, after: ThreadView,
    )
        requires
            self.issued_producer(handle), handle.sampled_size(sample, before, after),
        ensures
            self.sampled_size(sample, before, after),
            !sample.is_bounded() ==> sample.window() == 2 * (self.configured_ring_slots() as int - 1),
    {
        self.bind_size_layout();
    }

    /// Identify the queue and the window used by this consumer's sample.
    #[cfg(verus_keep_ghost)]
    pub proof fn consumer_sample(
        &self, handle: &Consumer<T, C, S>,
        sample: SizeObservation, before: ThreadView, after: ThreadView,
    )
        requires
            self.issued_consumer(handle), handle.sampled_size(sample, before, after),
        ensures
            self.sampled_size(sample, before, after),
            !sample.is_bounded() ==> sample.window() == 2 * (self.configured_ring_slots() as int - 1),
    {
        self.bind_size_layout();
    }

    /// All three wrappers sample the same head and tail histories.
    #[cfg(verus_keep_ghost)]
    pub proof fn issued_size_rights(
        &self, producer: &Producer<T, P, S>, consumer: &Consumer<T, C, S>,
        idle: IdleSize, before: ThreadView, after: ThreadView,
    )
        requires
            self.issued_producer(producer), self.issued_consumer(consumer),
            self.size_ready(idle, before) || producer.size_ready(idle, before) || consumer.size_ready(idle, before),
            after.contains(before),
        ensures
            self.size_ready(idle, after), producer.size_ready(idle, after), consumer.size_ready(idle, after),
    {
        ThreadView::contains_trans(after, before, idle.ready);
    }

    /// With both exclusive handles, the writer can be at most one requested capacity ahead.
    pub proof fn bounded_spsc_window(
        tracked &self,
        tracked producer: &Producer<T, P, S>,
        tracked consumer: &Consumer<T, C, S>,
        writer_view: ThreadView,
        reader_view: ThreadView,
        tracked credit: OpenInvariantCredit,
    )
        requires
            !P::MULTI && !C::MULTI,
            self.requested_bounded_capacity().is_some(),
            self.issued_producer(producer),
            self.issued_consumer(consumer),
            producer.spsc_attached_at(writer_view),
            consumer.spsc_attached_at(reader_view),
            consumer.can_release(reader_view),
        ensures
            consumer.spsc_ticket() <= producer.spsc_ticket()
                <= consumer.spsc_ticket() + self.requested_bounded_capacity().unwrap() as int,
            producer.spsc_head_floor() <= 2 * consumer.spsc_ticket(),
        opens_invariants any
    {
        self.bind_arc();
        producer.bind_custody();
        consumer.bind_custody();
        let ghost rid = self.arc().spsc_reader_id();
        self.arc().without_mc_excludes_mc_enrolled(rid);
        assert(self.arc().reader_enrolled(rid));
        assert(self.arc().writer_enrolled(self.arc().spsc_writer_id()));
        let tracked writer = producer.writer.borrow().tracked_borrow().borrow_progress();
        let tracked lease = consumer.reader.borrow().tracked_borrow();
        let ghost flag = self.arc().role_fields().consumer_flag();
        let tracked reader = lease.borrow_physical(flag.id(), consumer.carried().unwrap().stamp());
        (&*self.core).bounded_spsc_window(writer, reader, credit);
    }

    pub closed spec fn requested_bounded_capacity(&self) -> Option<u64> {
        self.arc().bounded_capacity()
    }

    /// Configured multi-consumer batch limit for this queue (`u64::MAX` by default).
    pub closed spec fn max_consume_batch_spec(&self) -> u64 {
        self.arc().batch_limit()
    }

    /// The requested bound, or `u64::MAX` for an unbounded queue.
    #[inline]
    pub fn capacity(&self) -> (capacity: u64)
        ensures capacity == match self.requested_bounded_capacity() {
            Some(requested) => requested,
            None => u64::MAX,
        },
        opens_invariants none
        no_unwind
    {
        self.core.capacity()
    }

    pub(super) proof fn bind_arc(&self)
        ensures
            self.arc() == self.core,
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
            forall |view: ThreadView| #[trigger] self.producer_checkout_ready(view)
                <==> self.producer_checkout_covered(view),
            forall |view: ThreadView| #[trigger] self.consumer_checkout_ready(view)
                <==> self.consumer_checkout_covered(view),
    {}


    pub closed spec fn producer_here(&self, handle: &Producer<T, P, S>) -> bool {
        self.producer_binding(handle)
    }

    pub(super) proof fn producer_binding_fact(&self, handle: &Producer<T, P, S>)
        ensures self.producer_here(handle) == self.producer_binding(handle),
    {}

    pub(in crate::queues) proof fn bind_checked_producer(&self, handle: &Producer<T, P, S>, seen: ThreadView)
        requires self.producer_here(handle), handle.can_use(seen),
        ensures handle.arc() == self.arc(),
            handle.carried() matches Some(right) && right.matches(&self.arc().role_fields().producer_flag())
                && seen.contains(right.required_view()),
    {
        self.producer_binding_fact(handle);
        handle.can_use_at(seen);
    }

    pub(super) open spec fn producer_binding(&self, handle: &Producer<T, P, S>) -> bool {
        &&& handle.arc() == self.arc()
        &&& handle.carried() matches Some(right)
        &&& right.matches(&self.arc().role_fields().producer_flag())
    }

    pub closed spec fn producer_checkout_ready(&self, view: ThreadView) -> bool {
        self.producer_checkout_covered(view)
    }

    pub(super) open spec fn producer_checkout_covered(&self, view: ThreadView) -> bool {
        &&& self.arc().role_fields().producer_flag().ready()
        &&& self.arc().role_fields().producer_flag().covers_startup(view)
    }

    pub(super) proof fn producer_checkout_at(&self, view: ThreadView)
        ensures self.producer_checkout_ready(view) == self.producer_checkout_covered(view),
    {}

    pub(super) proof fn retain_producer_checkout_view(&self, before: ThreadView, after: ThreadView)
        requires self.producer_checkout_ready(before), after.contains(before),
        ensures self.producer_checkout_ready(after),
    {
        self.producer_checkout_at(before);
        self.producer_checkout_at(after);
        if let Some(startup) = self.arc().role_fields().producer_flag().initial_reader_view() {
            ThreadView::contains_trans(after, before, startup);
        }
    }

    pub closed spec fn consumer_refused(&self, receipt: &FlagRefused, before: ThreadView, after: ThreadView) -> bool {
        self.refusal_facts(receipt, before, after)
    }

    pub(in crate::queues) open spec fn refusal_facts(&self, receipt: &FlagRefused, before: ThreadView, after: ThreadView) -> bool {
        &&& receipt.attempted(before, after)
        &&& receipt.flag() == self.arc().role_fields().consumer_flag().id()
        &&& receipt.cell() == self.arc().role_fields().consumer_flag().loc()
    }

    pub(in crate::queues) proof fn consumer_refused_is(&self, receipt: &FlagRefused, before: ThreadView, after: ThreadView)
        ensures self.consumer_refused(receipt, before, after) == self.refusal_facts(receipt, before, after),
    {}

    pub closed spec fn consumer_checkout_ready(&self, view: ThreadView) -> bool {
        self.consumer_checkout_covered(view)
    }

    pub closed spec fn has_shared_checkout(&self) -> bool {
        self.shared_checkout()
    }

    pub closed spec fn consumer_flag_ready(&self, view: ThreadView) -> bool {
        &&& self.arc().role_fields().consumer_flag().ready()
        &&& self.arc().role_fields().consumer_flag().covers_startup(view)
    }

    pub closed spec fn consumer_checkout_token(&self, pass: Checkout) -> bool {
        pass.id() == self.arc().role_fields().consumer_flag().checkout_id()
    }

    pub closed spec fn consumer_released(&self, receipt: &FlagReleased) -> bool {
        &&& receipt.flag() == self.arc().role_fields().consumer_flag().id()
        &&& receipt.history() == self.arc().role_fields().consumer_flag().release_history()
    }

    /// Withdraws the queue's exclusive consumer checkout token for a release -> try_consumer handoff.
    pub proof fn take_consumer_checkout(tracked &mut self, view: ThreadView) -> (tracked pass: Checkout)
        requires
            old(self).consumer_checkout_ready(view),
        ensures
            !final(self).has_shared_checkout(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_ready() == old(self).spsc_ready(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).mp_ready() == old(self).mp_ready(),
            forall |h: &Consumer<T, C, S>| #[trigger] final(self).consumer_here(h) == old(self).consumer_here(h),
            forall |h: &Producer<T, P, S>| #[trigger] final(self).producer_here(h) == old(self).producer_here(h),
            forall |v: ThreadView| #[trigger] final(self).consumer_flag_ready(v) == old(self).consumer_flag_ready(v),
            forall |v: ThreadView| #[trigger] old(self).consumer_checkout_ready(v) ==> final(self).consumer_flag_ready(v),
            forall |v: ThreadView| #[trigger] final(self).producer_checkout_ready(v) == old(self).producer_checkout_ready(v),
            forall |r: &FlagReleased| #[trigger] final(self).consumer_released(r) == old(self).consumer_released(r),
            final(self).consumer_flag_ready(view),
            final(self).consumer_checkout_token(pass),
            pass@.is_none(),
    {
        use_type_invariant(&*self);
        self.expose_spsc_ready();
        self.expose_mp_ready();
        let tracked pass = self.checkout.borrow_mut().tracked_take();
        self.expose_spsc_ready();
        self.expose_mp_ready();
        pass
    }

    /// Returns the queue's exclusive consumer checkout token after re-checkout.
    pub proof fn return_consumer_checkout(tracked &mut self, tracked pass: Checkout)
        requires
            !old(self).has_shared_checkout(),
            old(self).consumer_checkout_token(pass),
            pass@.is_none(),
        ensures
            final(self).has_shared_checkout(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_ready() == old(self).spsc_ready(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).mp_ready() == old(self).mp_ready(),
            forall |h: &Consumer<T, C, S>| #[trigger] final(self).consumer_here(h) == old(self).consumer_here(h),
            forall |h: &Producer<T, P, S>| #[trigger] final(self).producer_here(h) == old(self).producer_here(h),
            forall |v: ThreadView| #[trigger] final(self).consumer_flag_ready(v) == old(self).consumer_flag_ready(v),
            forall |v: ThreadView| #[trigger] final(self).consumer_flag_ready(v) ==> final(self).consumer_checkout_ready(v),
            forall |v: ThreadView| #[trigger] final(self).producer_checkout_ready(v) == old(self).producer_checkout_ready(v),
            forall |r: &FlagReleased| #[trigger] final(self).consumer_released(r) == old(self).consumer_released(r),
    {
        use_type_invariant(&*self);
        self.expose_spsc_ready();
        self.expose_mp_ready();
        *self.checkout.borrow_mut() = Some(pass);
        self.expose_spsc_ready();
        self.expose_mp_ready();
    }

    /// Ties a queue's checkout token predicate to a consumer handle belonging to the same queue.
    pub proof fn consumer_checkout_for(&self, handle: &Consumer<T, C, S>, pass: Checkout)
        requires
            self.consumer_here(handle),
        ensures
            handle.checkout_matches(pass) == self.consumer_checkout_token(pass),
    {}

    /// Proves `reserved_checkout(pass, view)` from `consumer_flag_ready` and a release reservation.
    pub proof fn prove_reserved_checkout(&self, pass: Checkout, view: ThreadView)
        requires
            self.consumer_flag_ready(view),
            self.consumer_checkout_token(pass),
            pass@ matches Some((_, seen)) && (view == seen || view.contains(seen)),
        ensures
            self.reserved_checkout(pass, view),
    {
        if let Some((_, seen)) = pass@ {
            if view == seen {
                ThreadView::contains_refl(view);
            }
        }
    }

    /// Derives `consumer_flag_ready(after)` from `consumer_checkout_ready(before)` at a later view.
    pub proof fn consumer_flag_ready_later(&self, before: ThreadView, after: ThreadView)
        requires
            self.consumer_flag_ready(before),
            after.contains(before),
        ensures
            self.consumer_flag_ready(after),
    {
        if let Some(startup) = self.arc().role_fields().consumer_flag().initial_reader_view() {
            ThreadView::contains_trans(after, before, startup);
        }
    }

    pub(super) open spec fn shared_checkout(&self) -> bool {
        self.checkout@ matches Some(pass) && pass.id() == self.arc().role_fields().consumer_flag().checkout_id()
            && pass@.is_none()
    }

    pub closed spec fn reserved_checkout(&self, pass: Checkout, view: ThreadView) -> bool {
        let flag = self.arc().role_fields().consumer_flag();
        &&& flag.ready() && flag.covers_startup(view)
        &&& pass.id() == flag.checkout_id()
        &&& pass@ matches Some((stamp, seen)) && view.contains(seen)
    }

    pub closed spec fn took_reservation(&self, pass: Checkout, returned: Checkout, handle: &Consumer<T, C, S>) -> bool {
        &&& handle.carried().unwrap().stamp() == pass@.unwrap().0 + 1
        &&& returned.id() == self.arc().role_fields().consumer_flag().checkout_id()
        &&& returned@.is_none()
    }

    pub(in crate::queues) proof fn reserved_checkout_is(&self, pass: Checkout, view: ThreadView)
        ensures self.reserved_checkout(pass, view) == {
            let flag = self.arc().role_fields().consumer_flag();
            &&& flag.ready() && flag.covers_startup(view)
            &&& pass.id() == flag.checkout_id()
            &&& pass@ matches Some((stamp, seen)) && view.contains(seen)
        },
    {}

    pub(in crate::queues) proof fn took_reservation_is(
        &self, pass: Checkout, returned: Checkout, handle: &Consumer<T, C, S>,
    )
        ensures self.took_reservation(pass, returned, handle) == {
            &&& handle.carried().unwrap().stamp() == pass@.unwrap().0 + 1
            &&& returned.id() == self.arc().role_fields().consumer_flag().checkout_id()
            &&& returned@.is_none()
        },
    {}

    pub(super) open spec fn consumer_checkout_covered(&self, view: ThreadView) -> bool {
        &&& self.arc().role_fields().consumer_flag().ready()
        &&& self.shared_checkout()
        &&& self.arc().role_fields().consumer_flag().covers_startup(view)
    }

    pub(super) proof fn consumer_checkout_at(&self, view: ThreadView)
        ensures self.consumer_checkout_ready(view) == self.consumer_checkout_covered(view),
    {}

    pub closed spec fn consumer_here(&self, handle: &Consumer<T, C, S>) -> bool {
        self.consumer_binding(handle)
    }

    pub(super) proof fn consumer_binding_fact(&self, handle: &Consumer<T, C, S>)
        ensures self.consumer_here(handle) == self.consumer_binding(handle),
    {}

    pub(super) open spec fn consumer_binding(&self, handle: &Consumer<T, C, S>) -> bool {
        &&& handle.arc() == self.arc()
        &&& handle.carried() matches Some(right)
        &&& right.matches(&self.arc().role_fields().consumer_flag())
    }

}

impl<T, S: SlotStorage<T>> Queue<T, Single, Single, S> {
    /// Borrowing the single writer holds the source tail fixed through the transfer.
    pub proof fn spsc_transfer_bound<'a>(
        &self,
        tracked writer: &'a Producer<T, Single, S>,
        source: &Consumer<T, Single, S>,
        writer_view: ThreadView,
    ) -> (tracked bound: TransferBound<'a, T, S>)
        requires
            self.issued_producer(writer),
            self.issued_consumer(source),
            writer.spsc_attached_at(writer_view),
        ensures
            bound.matches_source(source),
            bound.available() == (writer.spsc_ticket() - source.spsc_ticket()) as nat,
            forall |i: int| #[trigger] bound.recorded_item(i)
                == TransferBound::published_by(writer, source.spsc_ticket() + i),
    {
        Single::requires_exclusive_ownership();
        writer.bind_custody();
        writer.expose_spsc_attached(writer_view);
        let tracked lease = writer.writer.borrow().tracked_borrow();
        let ghost flag = writer.arc().role_fields().producer_flag();
        let ghost role = writer.custody@.unwrap();
        lease.valid_progress(flag.id(), role.stamp());
        assert(writer.arc().writer_enrolled(writer.arc().spsc_writer_id()));
        let tracked state = lease.borrow_progress();
        let tracked bound = TransferBound {
            recorder: Some((writer.enqueues.borrow(), Ghost(writer.spsc_registry()))),
            writer: Some(state), cycle: None,
            first: source.spsc_ticket(), end: state.writer()@.end,
        };
        bound.expose_source(source);
        bound.expose_recorder(writer);
        bound.expose_available();
        bound
    }
}

impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    #[cfg(verus_keep_ghost)]
    pub closed spec fn size_ready(&self, idle: IdleSize, before: ThreadView) -> bool {
        self.arc().size_ready(idle, before)
    }

    #[cfg(verus_keep_ghost)]
    pub closed spec fn sampled_size(&self, obs: SizeObservation, before: ThreadView, after: ThreadView) -> bool {
        self.arc().sampled_size(obs, before, after)
    }

    #[cfg(verus_keep_ghost)]
    pub(in crate::queues) proof fn expose_size(&self)
        ensures
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
            forall |idle: IdleSize, before: ThreadView|
                #[trigger] self.size_ready(idle, before) == self.arc().size_ready(idle, before),
            forall |obs: SizeObservation, before: ThreadView, after: ThreadView|
                #[trigger] self.sampled_size(obs, before, after) == self.arc().sampled_size(obs, before, after),
    {}

    pub(in crate::queues) closed spec fn arc(&self) -> Arc<Core<T, S>> { self.core }

    pub closed spec fn queue_id(&self) -> Loc { self.arc().claim_flag() }

    pub closed spec fn requested_bounded_capacity(&self) -> Option<u64> {
        self.arc().bounded_capacity()
    }

    /// The requested bound, or `u64::MAX` for an unbounded queue.
    #[inline]
    pub fn capacity(&self) -> (capacity: u64)
        ensures capacity == match self.requested_bounded_capacity() {
            Some(requested) => requested,
            None => u64::MAX,
        },
        opens_invariants none
        no_unwind
    {
        self.core.capacity()
    }

    pub(super) proof fn bind_arc(&self)
        ensures
            self.arc() == self.core,
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
    {}


    pub(in crate::queues) closed spec fn carried(&self) -> Option<RoleRight> { self.custody@ }

    pub(in crate::queues) closed spec fn carried_writer(&self) -> Option<WriterLease> { self.writer@ }

    pub closed spec fn shared_handle(&self) -> bool {
        self.carried().is_none()
            && self.carried_writer().is_none()
            && self.enqueues@ == Map::empty()
            && self.mp_sink@.is_none()
    }

    pub(super) proof fn bind_shared_handle(&self)
        ensures
            self.shared_handle()
                == (self.carried().is_none()
                    && self.carried_writer().is_none()
                    && self.enqueues@ == Map::empty()
                    && self.mp_sink@.is_none()),
    {}

    /// Publication receipt recorded by this producer handle for `ticket`, if published by it.
    pub closed spec fn enqueued_ticket(&self, ticket: int) -> Option<SpscEnqueue<T, S>> {
        if self.enqueues@.contains_key(ticket) {
            Some(self.enqueues@[ticket])
        } else {
            None
        }
    }

    /// Borrows the [`SpscEnqueue`] witness recorded for `ticket`.
    pub proof fn borrow_enqueue(tracked &self, ticket: int) -> (tracked enq: &SpscEnqueue<T, S>)
        requires
            self.enqueued_ticket(ticket).is_some(),
        ensures
            Some(*enq) == self.enqueued_ticket(ticket),
    {
        self.enqueues.borrow().tracked_borrow(ticket)
    }

    pub(super) proof fn bind_custody(&self)
        ensures
            self.carried() == self.custody@,
            self.carried_writer() == self.writer@,
            forall |t: int| #[trigger] self.enqueued_ticket(t) == (
                if self.enqueues@.contains_key(t) { Some(self.enqueues@[t]) } else { None }
            ),
    {}

    pub closed spec fn carries_enrolled_writer(&self) -> bool {
        self.matches_writer_enrollment()
    }

    pub(in crate::queues) open spec fn matches_writer_enrollment(&self) -> bool {
        forall |id| #[trigger] self.arc().writer_enrolled(id) ==> WriterLease::writer_id(self.carried_writer()) == Some(id)
    }

    pub(in crate::queues) proof fn bind_writer_enrollment(&self)
        ensures self.carries_enrolled_writer() == self.matches_writer_enrollment(),
    {}

    pub closed spec fn can_release(&self, view: ThreadView) -> bool {
        self.release_bound() && self.accessible_at(view)
    }

    pub(in crate::queues) proof fn can_release_at(&self, view: ThreadView)
        ensures self.can_release(view) == (self.release_bound() && self.accessible_at(view)),
    {}

    /// What the automatic drop hook assumes: the handle can be released under the dropping
    /// thread's view. It is the precondition of `release_claim`.
    pub open spec fn droppable(&self, view: ThreadView) -> bool {
        self.can_release(view) && self.can_use(view)
    }

    pub(in crate::queues) open spec fn release_bound(&self) -> bool {
        let flag = self.arc().role_fields().producer_flag();
        &&& self.carried() matches Some(right)
        &&& right.matches(&flag)
        &&& right.writer_id() == WriterLease::writer_id(self.carried_writer())
        &&& self.carried_writer() matches Some(lease) ==> {
            &&& lease.matches(flag.id(), right.stamp())
            &&& flag.writer_head() == Some(lease.progress().head())
        }
    }


    pub closed spec fn can_use(&self, view: ThreadView) -> bool {
        self.accessible_at(view)
    }

    pub(in crate::queues) open spec fn accessible_at(&self, view: ThreadView) -> bool {
        &&& self.carried() matches Some(right) && view.contains(right.required_view())
        &&& self.carried_writer() matches Some(lease) ==> view.contains(lease.progress().required_view())
    }

    pub(in crate::queues) proof fn can_use_at(&self, view: ThreadView)
        ensures self.can_use(view) == self.accessible_at(view),
    {}

    /// True when two producer snapshots belong to the same underlying queue and role custody.
    pub closed spec fn same_handle_as(&self, other: &Self) -> bool {
        self.arc() == other.arc() && self.carried() == other.carried()
            && self.shared_handle() == other.shared_handle()
    }

    pub(in crate::queues) proof fn bind_same_handle(&self, other: &Self)
        ensures
            self.same_handle_as(other) == (self.arc() == other.arc()
                && self.carried() == other.carried()
                && self.shared_handle() == other.shared_handle()),
            self.carried().is_some() ==> !self.shared_handle(),
            other.carried().is_some() ==> !other.shared_handle(),
    {}

    /// Reflexivity of `same_handle_as`.
    pub proof fn same_handle_refl(&self)
        ensures self.same_handle_as(self),
    {}

    /// Symmetry of `same_handle_as`.
    pub proof fn same_handle_sym(&self, other: &Self)
        requires self.same_handle_as(other),
        ensures other.same_handle_as(self),
    {}

    /// Transitivity of `same_handle_as`.
    pub proof fn same_handle_trans(&self, mid: &Self, other: &Self)
        requires self.same_handle_as(mid), mid.same_handle_as(other),
        ensures self.same_handle_as(other),
    {}

    /// Preserves `droppable`, `can_use`, and `can_release` under any later thread view.
    pub proof fn droppable_later(&self, before: ThreadView, after: ThreadView)
        requires self.droppable(before), after.contains(before),
        ensures self.droppable(after), self.can_use(after), self.can_release(after),
    {
        if let Some(right) = self.carried() {
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(after, before, right.required_view());
        }
        if let Some(lease) = self.carried_writer() {
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(after, before, lease.progress().required_view());
        }
    }

    /// Preserves `Queue::producer_here` and `Queue::issued_producer` across operations on `&mut self`.
    pub proof fn same_handle_preserves_producer<C: Role>(
        &self, other: &Self, queue: &Queue<T, P, C, S>,
    )
        requires self.same_handle_as(other),
        ensures
            queue.producer_here(self) == queue.producer_here(other),
            queue.issued_producer(self) == queue.issued_producer(other),
    {
        queue.producer_origin(self);
        queue.producer_origin(other);
        queue.producer_binding_fact(self);
        queue.producer_binding_fact(other);
    }

    /// The checkout carries the observation that transferred this writer.
    pub closed spec fn writer_at_checkout(&self) -> bool {
        self.carried() matches Some(right) &&
            right.resumed_writer(&self.arc().role_fields().producer_flag(), self.carried_writer())
    }

    /// The successful comparison read this exact release of the producer role.
    pub closed spec fn acquired_writer_from(&self, release: &FlagReleased) -> bool {
        &&& release.history() == self.arc().role_fields().producer_flag().release_history()
        &&& self.carried() matches Some(right) && right.stamp() == release.store().timestamp + 1
    }

    /// A direct successor starts at the released tail, including when the prior writer was idle.
    pub proof fn writer_handoff(tracked &self, tracked release: &FlagReleased)
        requires self.writer_at_checkout(), release.writer_end().is_some(),
        ensures self.acquired_writer_from(release) ==> self.spsc_ticket() == release.writer_end().unwrap(),
    {
        if self.acquired_writer_from(release) {
            self.bind_custody();
            self.custody.borrow().tracked_borrow().received_writer_release(
                &self.arc().role_fields().producer_flag(), self.carried_writer(), release,
            );
        }
    }

    /// True when this producer handle carries an active enrolled SPSC writer ready at `view`.
    pub closed spec fn spsc_attached_at(&self, view: ThreadView) -> bool {
        &&& self.arc().spsc_attached()
        &&& self.release_bound()
        &&& self.accessible_at(view)
        &&& self.carries_enrolled_writer()
    }

    /// Both snapshots use the same bounded allocation and its original slots.
    pub closed spec fn same_bounded_storage(&self, previous: &Self) -> bool {
        &&& self.arc().fixed_writer_ring()
        &&& previous.arc().fixed_writer_ring()
        &&& self.arc().bounded_lease() == previous.arc().bounded_lease()
    }

    /// A single writer keeps its physical ring through success or refusal.
    pub proof fn bounded_writer_storage(&self, previous: &Self, view: ThreadView)
        requires
            self.same_handle_as(previous),
            self.spsc_attached_at(view),
            self.requested_bounded_capacity().is_some(),
        ensures self.same_bounded_storage(previous),
    {
        self.arc().establish_fixed_writer_ring();
    }

    /// Publication registry identity of this SPSC producer's queue.
    pub closed spec fn spsc_registry(&self) -> vstd::tokens::InstanceId {
        self.arc().spsc_registry_id()
    }

    /// Next logical FIFO ticket to be published by this SPSC producer.
    pub closed spec fn spsc_ticket(&self) -> int {
        self.carried_writer().unwrap().progress().writer()@.end
    }

    /// The writer's last acquired head in counter units.
    pub closed spec fn spsc_head_floor(&self) -> int {
        self.carried_writer().unwrap().progress().writer()@.floor.position
    }

    pub(in crate::queues) proof fn expose_spsc_attached(&self, view: ThreadView)
        ensures
            self.spsc_attached_at(view) <==> (
                self.arc().spsc_attached()
                && self.release_bound()
                && self.accessible_at(view)
                && self.carries_enrolled_writer()
            ),
            self.spsc_registry() == self.arc().spsc_registry_id(),
            self.carried_writer() matches Some(lease) ==> self.spsc_head_floor() == lease.progress().writer()@.floor.position,
            self.carried_writer() matches Some(lease) ==> self.spsc_ticket() == lease.progress().writer()@.end,
    {}

    /// Monotonicity of `spsc_attached_at` under a later thread view.
    pub proof fn spsc_attached_later(&self, before: ThreadView, after: ThreadView)
        requires self.spsc_attached_at(before), after.contains(before),
        ensures
            self.spsc_attached_at(after),
            self.droppable(after),
            self.can_use(after),
            self.can_release(after),
    {
        if let Some(right) = self.carried() {
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(after, before, right.required_view());
        }
        if let Some(lease) = self.carried_writer() {
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(after, before, lease.progress().required_view());
        }
    }

    /// Combines a queue's `spsc_ready()` witness with a checked-out single producer handle.
    pub proof fn attach_spsc_from_queue<C: Role>(
        &self, queue: &Queue<T, P, C, S>, view: ThreadView,
    )
        requires
            queue.spsc_ready(),
            queue.producer_here(self),
            self.can_use(view),
            self.can_release(view),
            self.carries_enrolled_writer(),
        ensures
            self.spsc_attached_at(view),
            self.spsc_registry() == queue.spsc_registry(),
    {
        queue.bind_spsc_ready();
        queue.producer_binding_fact(self);
        self.can_use_at(view);
        self.can_release_at(view);
    }

    /// True when this producer belongs to an active live multi-producer queue.
    pub closed spec fn mp_ready(&self) -> bool {
        self.arc().mp_attached()
    }

    pub(in crate::queues) proof fn bind_mp_ready(&self)
        requires self.mp_ready(),
        ensures self.arc().mp_attached(),
    {}

    /// Transfers `Queue::mp_ready()` onto a producer issued by `queue`.
    pub proof fn bind_mp_ready_from_queue<C: Role>(&self, queue: &Queue<T, P, C, S>)
        requires
            queue.mp_ready(),
            queue.issued_producer(self),
        ensures
            self.mp_ready(),
    {
        queue.bind_mp_ready();
        queue.producer_origin(self);
    }

    pub(in crate::queues) proof fn authenticate_spsc(
        tracked &self,
        tracked credit: vstd::invariant::OpenInvariantCredit,
    )
        requires
            self.arc().spsc_attached(),
            self.release_bound(),
            self.carries_enrolled_writer(),
        ensures
            self.carried_writer() matches Some(lease)
                && self.arc().spsc_writer_matches(lease.progress()),
        opens_invariants [crate::queues::core::assembly::activation::bounded_slot_namespace()]
    {
        self.bind_arc();
        self.bind_custody();
        self.bind_writer_enrollment();
        let ghost wid = self.arc().spsc_writer_id();
        assert(self.arc().writer_enrolled(wid));
        let tracked lease = self.writer.borrow().tracked_borrow();
        let ghost flag = self.arc().role_fields().producer_flag();
        let ghost role = self.custody@.unwrap();
        lease.valid_progress(flag.id(), role.stamp());
        (&*self.core).authenticate_spsc_writer(lease.borrow_progress(), credit);
    }

}

impl<T, C: Role, S: SlotStorage<T>> Consumer<T, C, S> {
    #[cfg(verus_keep_ghost)]
    pub closed spec fn size_ready(&self, idle: IdleSize, before: ThreadView) -> bool {
        self.arc().size_ready(idle, before)
    }

    #[cfg(verus_keep_ghost)]
    pub closed spec fn sampled_size(&self, obs: SizeObservation, before: ThreadView, after: ThreadView) -> bool {
        self.arc().sampled_size(obs, before, after)
    }

    #[cfg(verus_keep_ghost)]
    pub(in crate::queues) proof fn expose_size(&self)
        ensures
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
            forall |idle: IdleSize, before: ThreadView|
                #[trigger] self.size_ready(idle, before) == self.arc().size_ready(idle, before),
            forall |obs: SizeObservation, before: ThreadView, after: ThreadView|
                #[trigger] self.sampled_size(obs, before, after) == self.arc().sampled_size(obs, before, after),
    {}

    pub(in crate::queues) closed spec fn arc(&self) -> Arc<Core<T, S>> { self.core }

    pub closed spec fn queue_id(&self) -> Loc { self.arc().claim_flag() }

    pub closed spec fn requested_bounded_capacity(&self) -> Option<u64> {
        self.arc().bounded_capacity()
    }

    /// Configured multi-consumer batch limit on this consumer's queue (`u64::MAX` by default).
    pub closed spec fn max_consume_batch_spec(&self) -> u64 {
        self.arc().batch_limit()
    }

    /// True when this consumer belongs to an SPSC-protocol queue (e.g. `SpscQueue` or `SpmcQueue`).
    pub closed spec fn spsc_ready(&self) -> bool {
        &&& self.arc().spsc_attached()
        &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().spsc_reader_id()))
    }

    /// True when this consumer belongs to a live multi-producer queue (e.g. `MpscQueue` or `MpmcQueue`).
    pub closed spec fn mp_ready(&self) -> bool {
        &&& self.arc().mp_attached()
        &&& (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()))
    }

    pub(in crate::queues) proof fn expose_ready_flags(&self)
        ensures
            self.spsc_ready() == (
                self.arc().spsc_attached()
                && (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().spsc_reader_id()))
            ),
            self.mp_ready() == (
                self.arc().mp_attached()
                && (C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()))
            ),
            self.spsc_registry() == self.arc().spsc_registry_id(),
    {}

    pub(in crate::queues) proof fn bind_spsc_ready(&self)
        requires self.spsc_ready(),
        ensures
            self.arc().spsc_attached(),
            C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().spsc_reader_id()),
            self.spsc_registry() == self.arc().spsc_registry_id(),
    {}

    pub(in crate::queues) proof fn bind_mp_ready(&self)
        requires self.mp_ready(),
        ensures
            self.arc().mp_attached(),
            C::MULTI ==> self.arc().mc_reader_enrolled(self.arc().mp_reader_id()),
    {}

    /// Transfers `Queue::spsc_ready()` and `Queue::spsc_registry()` onto a consumer issued by `queue`.
    pub proof fn bind_spsc_ready_from_queue<P: Role>(&self, queue: &Queue<T, P, C, S>)
        requires
            queue.spsc_ready(),
            queue.issued_consumer(self),
        ensures
            self.spsc_ready(),
            self.spsc_registry() == queue.spsc_registry(),
    {
        queue.bind_spsc_ready();
        queue.consumer_origin(self);
    }

    /// Transfers `Queue::mp_ready()` onto a consumer issued by `queue`.
    pub proof fn bind_mp_ready_from_queue<P: Role>(&self, queue: &Queue<T, P, C, S>)
        requires
            queue.mp_ready(),
            queue.issued_consumer(self),
        ensures
            self.mp_ready(),
    {
        queue.bind_mp_ready();
        queue.consumer_origin(self);
    }

    /// The requested bound, or `u64::MAX` for an unbounded queue.
    #[inline]
    pub fn capacity(&self) -> (capacity: u64)
        ensures capacity == match self.requested_bounded_capacity() {
            Some(requested) => requested,
            None => u64::MAX,
        },
        opens_invariants none
        no_unwind
    {
        self.core.capacity()
    }

    pub(super) proof fn bind_arc(&self)
        ensures
            self.arc() == self.core,
            self.queue_id() == self.arc().claim_flag(),
            self.requested_bounded_capacity() == self.arc().bounded_capacity(),
    {}

    pub closed spec fn reserved_consumption(&self, idle: McIdle) -> bool {
        self.arc().reserved_consumption(idle)
    }

    pub closed spec fn shared_consumption(&self) -> bool {
        self.arc().shared_consumption()
    }

    pub closed spec fn permits_shared(&self, extra: Option<&Checkout>) -> bool {
        self.arc().permits_shared(extra)
    }

    pub(in crate::queues) proof fn expose_consumption(&self, extra: Option<&Checkout>)
        ensures
            self.shared_consumption() == self.arc().shared_consumption(),
            self.permits_shared(extra) == self.arc().permits_shared(extra),
            forall |right: McIdle| #[trigger] self.reserved_consumption(right)
                == self.arc().reserved_consumption(right),
    {}

    /// Permanently relinquishes the idle reservation. The proof token can be cloned or borrowed.
    pub proof fn share_consumption(
        tracked &self, tracked credit: OpenInvariantCredit, tracked idle: McIdle,
    ) -> (tracked shared: Shared<Checkout>)
        requires self.reserved_consumption(idle),
        ensures self.permits_shared(Some(&shared@)),
        opens_invariants [claim_namespace()]
    {
        self.core.share_consumption(credit, idle)
    }

    /// Takes the queue's multi-consumer claim, or returns the refusal of the claim flag.
    #[inline(always)]
    pub(in crate::queues) fn try_take_claim(
        &self,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(start): Tracked<ViewSeen>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(peer): Tracked<crate::queues::consumer_claim::HeldClaim<'_>>,
    )
        -> ((acquired, right, refused, exclusive): McClaimAttempt)
        requires
            peer matches Some(other) ==> other.id() == self.queue_id() && other@.1,
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> self.reserved_consumption(token),
        ensures
            peer.is_some() ==> !acquired,
            acquired ==> right@.unwrap().0.id() == self.queue_id() && right@.unwrap().0@.1,
            exclusive@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& acquired
                &&& exclusive@.unwrap().id() == self.arc().mc_lock_spec().checkout_id()
                &&& exclusive@.unwrap()@.is_none()
                &&& self.arc().mc_lock_spec().reader_role()
                &&& right@.unwrap().2 matches Some(lease)
                &&& lease.physical()@.published == token.published()
            },
            acquired ==> right@.unwrap().1@.contains(start@),
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.arc().claim_flag()),
            acquired ==> (forall|id: Loc| #[trigger] self.arc().mc_reader_enrolled(id) ==> {
                &&& right@.unwrap().2 matches Some(lease)
                &&& lease.physical().id() == id
                &&& lease.head() == self.arc().head_counter().loc()
            }),
            !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == self.arc().claim_flag()
                && refusal.cell() == self.arc().claim_cell()),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        let result = self.core.try_take_claim(Tracked(extra), Tracked(start), Tracked(idle), Tracked(peer));
        proof {
            if result.0 {
                crate::queues::consumer_claim::claim_identifies_reader(result.1@.unwrap(), self.queue_id());
            }
        }
        result
    }

    /// Releases the multi-consumer claim taken from this queue.
    #[inline(always)]
    pub(in crate::queues) fn release_claim_right(
        &self,
        Tracked(right): Tracked<ConsumerRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(exclusive): Tracked<&mut Option<Checkout>>,
    )
        -> (released: Tracked<FlagReleased>)
        requires
            *old(exclusive) matches Some(pass) ==> self.arc().mc_lock_spec().reader_role()
                && pass.id() == self.arc().mc_lock_spec().checkout_id() && pass@.is_none(),
            old(view)@ == right.1@,
            belongs_to(right, self.arc().claim_flag()),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> pass.id() == self.arc().mc_lock_spec().checkout_id()
                && pass@ == Some((released@.store().timestamp, final(view)@)),
            final(view)@.contains(old(view)@),
            released@.history() == self.arc().mc_lock_spec().release_history(),
            right.2 matches Some(lease) ==> released@.spsc_progress() matches Some(p)
                && p.0 == lease.physical()@.published,
            released@.flag() == self.arc().claim_flag(), released@.cell() == self.arc().claim_cell(),
            released@.acquired() == right.0@.0,
            released@.store().timestamp > right.0@.0,
            released@.store().order == Ordering::Release,
            released@.store().message_view.contains(right.1@),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        self.core.release_claim_right(Tracked(right), Tracked(view), Tracked(exclusive))
    }


    pub(in crate::queues) closed spec fn carried(&self) -> Option<RoleRight> { self.custody@ }

    pub(super) proof fn bind_custody(&self)
        ensures
            self.carried() == self.custody@,
            self.carried_reader() == self.reader@,
            self.held_front() == self.front@,
            self.carried_view() == self.single_view@,
            self.carried_spsc_active() == self.spsc_active@,
            self.carried_mp_active() == self.mp_active@,
    {}

    #[verifier::type_invariant]
    pub(in crate::queues::queue) open spec fn consumer_protocol_wf(&self) -> bool {
        &&& C::MULTI ==> self.core.has_mc_consumer_protocol()
        &&& !C::MULTI ==> self.core.without_mc_reader_enrollment()
    }

    pub(in crate::queues) proof fn expose_mc_protocol(tracked &self)
        requires C::MULTI,
        ensures self.arc().has_mc_consumer_protocol(),
    {
        use_type_invariant(self);
    }

    pub(in crate::queues) proof fn expose_single_protocol(tracked &self)
        requires !C::MULTI,
        ensures self.arc().without_mc_reader_enrollment(),
    {
        use_type_invariant(self);
    }


    pub(in crate::queues) closed spec fn carried_reader(&self) -> Option<ReaderLease> { self.reader@ }

    pub(in crate::queues) closed spec fn held_front(&self) -> Option<ReceiverFront<S>> { self.front@ }

    pub(in crate::queues) closed spec fn carried_view(&self) -> Option<ViewSeen> { self.single_view@ }

    pub(in crate::queues) closed spec fn carried_spsc_active(
        &self,
    ) -> Option<crate::queues::core::assembly::SpscActiveFront<T, S>> {
        self.spsc_active@
    }

    pub(in crate::queues) closed spec fn carried_mp_active(
        &self,
    ) -> Option<crate::queues::core::assembly::mp_protocol::MpActiveFront<T, S>> {
        self.mp_active@
    }

    pub closed spec fn shared_handle(&self) -> bool {
        self.carried().is_none() && self.carried_reader().is_none()
            && self.held_front().is_none() && self.carried_view().is_none()
            && self.carried_spsc_active().is_none()
            && self.carried_mp_active().is_none()
    }

    pub(in crate::queues) proof fn bind_shared_handle(&self)
        ensures
            self.shared_handle()
                == (self.carried().is_none() && self.carried_reader().is_none()
                    && self.held_front().is_none() && self.carried_view().is_none()
                    && self.carried_spsc_active().is_none()
                    && self.carried_mp_active().is_none()),
    {}

    pub(in crate::queues) closed spec fn single_mp_ready(&self, reader_id: Loc) -> bool {
        &&& self.carried() matches Some(right)
        &&& self.carried_reader() matches Some(lease)
        &&& self.carried_view() matches Some(seen)
        &&& self.held_front().is_none()
        &&& right.matches(&self.arc().role_fields().consumer_flag())
        &&& right.reader_id() == Some(reader_id)
        &&& right.parking_id().is_none()
        &&& lease.matches(self.arc().role_fields().consumer_flag().id(), right.stamp())
        &&& lease.head() == self.arc().head_counter().loc()
        &&& lease.physical().id() == reader_id
        &&& lease.at_published_head()
        &&& lease.ready_to_return()
        &&& lease.parking_id().is_none()
        &&& lease.parking_receipt().is_none()
        &&& seen@.contains(right.required_view())
        &&& seen@.contains(lease.required_view())
    }

    pub(in crate::queues) closed spec fn shared_mp_ready(&self, reader_id: Loc) -> bool {
        self.arc().mc_reader_enrolled(reader_id)
    }

    pub(in crate::queues) proof fn expose_mp_ready(&self, reader_id: Loc)
        ensures
            self.shared_mp_ready(reader_id) == self.arc().mc_reader_enrolled(reader_id),
            self.bounded_ticket() == self.carried_reader().unwrap().physical()@.published,
            self.single_mp_ready(reader_id) == (
                self.carried() matches Some(right)
                && self.carried_reader() matches Some(lease)
                && self.carried_view() matches Some(seen)
                && self.held_front().is_none()
                && right.matches(&self.arc().role_fields().consumer_flag())
                && right.reader_id() == Some(reader_id)
                && right.parking_id().is_none()
                && lease.matches(self.arc().role_fields().consumer_flag().id(), right.stamp())
                && lease.head() == self.arc().head_counter().loc()
                && lease.physical().id() == reader_id
                && lease.at_published_head()
                && lease.ready_to_return()
                && lease.parking_id().is_none()
                && lease.parking_receipt().is_none()
                && seen@.contains(right.required_view())
                && seen@.contains(lease.required_view())
            ),
    {}

    pub(in crate::queues) proof fn attach_single_view(tracked &mut self, tracked seen: ViewSeen)
        requires
            old(self).carried_view().is_none(),
            old(self).held_front().is_none(),
            old(self).carried() matches Some(right) && seen@.contains(right.required_view()),
            old(self).carried_reader() matches Some(lease) && seen@.contains(lease.required_view()),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).carried() == old(self).carried(),
            final(self).carried_reader() == old(self).carried_reader(),
            final(self).held_front() == old(self).held_front(),
            final(self).carried_view() == Some(seen),
            final(self).can_use(seen@),
            final(self).can_release(seen@) == old(self).can_release(seen@),
            final(self).droppable(seen@) == old(self).droppable(seen@),
    {
        use_type_invariant(&*self);
        *self.single_view.borrow_mut() = Some(seen);
    }

    pub(crate) closed spec fn bounded_ticket(&self) -> int {
        self.carried_reader().unwrap().physical()@.published
    }

    pub(in crate::queues) proof fn take_single_mp_parts(tracked &mut self, reader_id: Loc)
        -> (tracked out: (crate::queues::consumer_reader::PhysicalReader, ViewSeen))
        requires old(self).single_mp_ready(reader_id),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).carried() == old(self).carried(),
            final(self).held_front().is_none(),
            final(self).carried_reader().is_none(),
            final(self).carried_view().is_none(),
            out.0.id() == reader_id,
            out.0@.published == old(self).bounded_ticket(),
            !out.0@.parked,
            out.0@.at_published_head(),
            out.1@.contains(out.0@.seen),
            old(self).carried() matches Some(right) && out.1@.contains(right.required_view()),
    {
        use_type_invariant(&*self);
        let ghost flag_id = self.arc().role_fields().consumer_flag().id();
        let ghost stamp = self.carried().unwrap().stamp();
        let tracked lease = self.reader.borrow_mut().tracked_take();
        let tracked seen = self.single_view.borrow_mut().tracked_take();
        let tracked physical = lease.into_plain_physical(flag_id, stamp);
        (physical, seen)
    }

    pub(in crate::queues) proof fn restore_single_mp_parts(
        tracked &mut self,
        reader_id: Loc,
        tracked physical: crate::queues::consumer_reader::PhysicalReader,
        tracked seen: ViewSeen,
    )
        requires
            old(self).carried() matches Some(right) && {
                &&& right.matches(&old(self).arc().role_fields().consumer_flag())
                &&& right.reader_id() == Some(reader_id)
                &&& right.parking_id().is_none()
                &&& seen@.contains(right.required_view())
            },
            old(self).held_front().is_none(),
            old(self).carried_reader().is_none(),
            old(self).carried_view().is_none(),
            physical.id() == reader_id,
            !physical@.parked,
            physical@.at_published_head(),
            seen@.contains(physical@.seen),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).carried() == old(self).carried(),
            final(self).single_mp_ready(reader_id),
            final(self).bounded_ticket() == physical@.published,
            final(self).carried_view() == Some(seen),
    {
        use_type_invariant(&*self);
        let ghost flag_id = self.arc().role_fields().consumer_flag().id();
        let ghost stamp = self.carried().unwrap().stamp();
        let ghost head = self.arc().head_counter().loc();
        let tracked lease = ReaderLease::bind(head, flag_id, stamp, None, physical);
        *self.reader.borrow_mut() = Some(lease);
        *self.single_view.borrow_mut() = Some(seen);
    }

    pub closed spec fn carries_enrolled_reader(&self) -> bool {
        self.matches_reader_enrollment()
    }

    pub(in crate::queues) open spec fn matches_reader_enrollment(&self) -> bool {
        &&& self.arc().without_mc_reader_enrollment()
        &&& forall |id: vstd::resource::Loc| #[trigger] self.arc().reader_enrolled(id)
            ==> (self.carried_reader() matches Some(lease)
                && lease.physical().id() == id && lease.parking_id() == self.arc().reader_parking_id())
    }

    pub(in crate::queues) proof fn bind_reader_enrollment(&self)
        ensures self.carries_enrolled_reader() == self.matches_reader_enrollment(),
    {}

    pub closed spec fn can_release(&self, view: ThreadView) -> bool {
        self.release_bound() && self.accessible_at(view)
    }

    pub(in crate::queues) proof fn can_release_at(&self, view: ThreadView)
        ensures self.can_release(view) == (self.release_bound() && self.accessible_at(view)),
    {}

    /// The reader the handle carries, if any, is ready to be consumed from, and a front a previous
    /// holder parked is back in the reader's receipt: the receipt matches the reader and the flag.
    pub closed spec fn carries_ready_reader(&self) -> bool {
        self.ready_reader_facts()
    }

    pub(in crate::queues) open spec fn ready_reader_facts(&self) -> bool {
        &&& self.carried() matches Some(right)
            && right.checked_out(&self.arc().role_fields().consumer_flag(), self.carried_reader())
        &&& self.carried_reader() matches Some(lease) ==> {
            &&& lease.ready_to_return()
            &&& lease.parking_receipt() matches Some(receipt) ==> receipt.mark().is_some()
                ==> receipt.matches_reader(lease.physical(), self.arc().role_fields().consumer_flag().id())
        }
    }

    /// `carries_ready_reader`, stated for the modules of the queue.
    pub(in crate::queues) proof fn carries_ready_reader_is(&self)
        ensures self.carries_ready_reader() == self.ready_reader_facts(),
    {}

    /// What the automatic drop hook assumes: the handle can be released under the dropping
    /// thread's view. It is the precondition of `release_claim`.
    pub open spec fn droppable(&self, view: ThreadView) -> bool {
        self.can_release(view) || self.held_releasable(view) || self.spsc_releasable(view) || self.mp_releasable(view)
    }

    /// The handle holds a front of its reader, and the drop can give it back: the release parks the
    /// claimed reader with the front, so the next holder of the role takes it again. The reader
    /// is lent to the front, its idle parking receipt is the one of this queue, and the front is
    /// ready to be consumed under the dropping thread's view.
    pub closed spec fn held_releasable(&self, view: ThreadView) -> bool {
        self.held_facts(view)
    }

    /// `held_releasable`, stated for the modules of the queue.
    pub(in crate::queues) proof fn held_releasable_is(&self, view: ThreadView)
        ensures self.held_releasable(view) == self.held_facts(view),
    {}

    /// The handle carries an active unified SPSC consumer front that `release_claim` parks back
    /// before releasing the single-consumer role flag.
    pub closed spec fn spsc_releasable(&self, view: ThreadView) -> bool {
        self.spsc_active_facts(view)
    }

    pub(in crate::queues) proof fn spsc_releasable_is(&self, view: ThreadView)
        ensures self.spsc_releasable(view) == self.spsc_active_facts(view),
    {}

    /// The handle carries an active live-MP consumer front that `release_claim` parks back
    /// before releasing the single-consumer role flag.
    pub closed spec fn mp_releasable(&self, view: ThreadView) -> bool {
        self.mp_active_facts(view)
    }

    pub(in crate::queues) proof fn mp_releasable_is(&self, view: ThreadView)
        ensures self.mp_releasable(view) == self.mp_active_facts(view),
    {}

    /// A thread that peeks, does other work and drops: the handle stays droppable under any
    /// later view of the same thread.
    pub proof fn droppable_later(&self, earlier: ThreadView, later: ThreadView)
        requires self.droppable(earlier), later.contains(earlier),
        ensures self.droppable(later),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        self.can_release_at(earlier);
        self.held_releasable_is(earlier);
        self.spsc_releasable_is(earlier);
        self.mp_releasable_is(earlier);
        if self.can_release(earlier) {
            self.can_release_at(later);
        } else if self.held_releasable(earlier) {
            if let Some(front) = self.held_front() {
                S::park_ready_later(
                    self.arc().bounded_state(), front, self.carried_reader().unwrap().physical(), earlier, later);
            }
            self.held_releasable_is(later);
        } else if self.spsc_releasable(earlier) {
            let active = self.carried_spsc_active().unwrap();
            let lease = self.carried_reader().unwrap();
            crate::queues::core::assembly::spsc_consumer_active_later(
                &*self.arc(), active.cursor, active.held, lease.physical(), earlier, later,
                active.held matches Some(hf) && hf.word_loan.is_some(),
            );
            self.spsc_releasable_is(later);
        } else {
            let active = self.carried_mp_active().unwrap();
            crate::queues::core::assembly::mp_protocol::mp_consumer_active_later(
                self.arc().mp_live_shared().constant(),
                self.arc().head_chunk_id(),
                active.cursor,
                active.held,
                earlier,
                later,
                active.held matches Some(h) && h.word_loan.is_some(),
            );
            self.mp_releasable_is(later);
        }
    }

    pub(in crate::queues) open spec fn held_facts(&self, view: ThreadView) -> bool {
        &&& self.carried_spsc_active().is_none()
        &&& self.carried_mp_active().is_none()
        &&& self.role_bound() &&& self.accessible_at(view)
        &&& !self.arc().without_bounded_protocol()
        &&& self.held_front() matches Some(front) && self.carried_reader() matches Some(lease) && {
            &&& S::park_ready(self.arc().bounded_state(), front, lease.physical(), view)
            &&& lease.held_idle_valid() &&& lease.parking_receipt().is_some()
            &&& lease.parking_id() == S::parking_id(self.arc().bounded_state())
        }
    }

    pub(in crate::queues) open spec fn spsc_idle_facts(&self, view: ThreadView) -> bool {
        &&& self.release_bound()
        &&& self.accessible_at(view)
        &&& self.carried_reader() matches Some(lease)
        &&& match lease.parking_receipt() {
            Some(r) => r.mark().is_some() ==> (
                self.arc().configuration().bounded_mode()
                && Some(r.id()) == S::parking_id(self.arc().bounded_state())
                && r.matches_reader(lease.physical(), self.arc().role_fields().consumer_flag().id())
            ),
            None => true,
        }
    }

    pub(in crate::queues) open spec fn spsc_active_facts(&self, view: ThreadView) -> bool {
        &&& self.held_front().is_none()
        &&& self.carried_mp_active().is_none()
        &&& self.role_bound()
        &&& self.accessible_at(view)
        &&& self.carries_enrolled_reader()
        &&& self.arc().spsc_attached()
        &&& self.carried_spsc_active() matches Some(active)
        &&& self.carried_reader() matches Some(lease)
        &&& (lease.parking_receipt() matches Some(receipt) ==> {
            &&& receipt.mark().is_none()
            &&& Some(receipt.id()) == lease.parking_id()
        })
        &&& crate::queues::core::assembly::spsc_consumer_active(
            &*self.arc(), active.cursor, active.held, lease.physical(), view,
            active.held matches Some(hf) && hf.word_loan.is_some(),
        )
        &&& lease.physical()@.published
            == crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket(lease.physical())
    }

    pub(in crate::queues) open spec fn mp_idle_facts(&self, view: ThreadView) -> bool {
        &&& self.release_bound()
        &&& self.accessible_at(view)
        &&& self.carried_reader() matches Some(lease)
        &&& lease.parking_id().is_none()
        &&& lease.parking_receipt().is_none()
    }

    pub(in crate::queues) open spec fn mp_active_facts(&self, view: ThreadView) -> bool {
        &&& self.held_front().is_none()
        &&& self.carried_spsc_active().is_none()
        &&& self.role_bound()
        &&& self.accessible_at(view)
        &&& self.carries_enrolled_reader()
        &&& self.arc().mp_attached()
        &&& self.carried_mp_active() matches Some(active)
        &&& self.carried_reader() matches Some(lease)
        &&& lease.parking_id().is_none()
        &&& lease.parking_receipt().is_none()
        &&& lease.physical().id() == self.arc().mp_reader_id()
        &&& lease.physical()@.loaned()
        &&& active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed
        &&& crate::queues::core::assembly::mp_protocol::mp_consumer_active(
            self.arc().mp_live_shared().constant(),
            self.arc().head_chunk_id(),
            active.cursor,
            active.held,
            view,
            active.held matches Some(h) && h.word_loan.is_some(),
        )
    }

    pub(in crate::queues) open spec fn release_bound(&self) -> bool {
        &&& self.held_front().is_none()
        &&& self.carried_spsc_active().is_none()
        &&& self.carried_mp_active().is_none()
        &&& self.role_bound()
        &&& self.carried_reader() matches Some(reader) ==> reader.ready_to_return()
    }

    /// The handle carries the right and the reader of its flag, whether or not the reader is
    /// lent to a held front: `release_bound` adds that no front is held and the reader is home.
    pub(in crate::queues) open spec fn role_bound(&self) -> bool {
        &&& self.arc().role_fields().consumer_flag().ready()
        &&& self.carried() matches Some(right)
        &&& right.matches(&self.arc().role_fields().consumer_flag())
        &&& right.reader_id() == ReaderLease::reader_id(self.carried_reader())
        &&& self.carried_reader() matches Some(reader) ==> {
            &&& reader.matches(self.arc().role_fields().consumer_flag().id(), right.stamp())
            &&& reader.head() == self.arc().head_counter().loc()
            &&& reader.parking_id() == right.parking_id()
            &&& self.arc().role_fields().consumer_flag().initial_reader_view().is_none() && reader.parking_id().is_some()
                ==> reader.parking_receipt().is_some()
        }
    }

    pub closed spec fn can_use(&self, view: ThreadView) -> bool {
        self.accessible_at(view)
    }

    pub(in crate::queues) open spec fn accessible_at(&self, view: ThreadView) -> bool {
        &&& self.carried() matches Some(right) && view.contains(right.required_view())
        &&& self.carried_reader() matches Some(reader) ==> view.contains(reader.required_view())
    }

    pub(in crate::queues) proof fn can_use_at(&self, view: ThreadView)
        ensures self.can_use(view) == self.accessible_at(view),
    {}

    /// True when two consumer snapshots belong to the same underlying queue and role custody.
    pub closed spec fn same_handle_as(&self, other: &Self) -> bool {
        self.arc() == other.arc() && self.carried() == other.carried()
            && self.shared_handle() == other.shared_handle()
    }

    pub(in crate::queues) proof fn bind_same_handle(&self, other: &Self)
        ensures
            self.same_handle_as(other) == (self.arc() == other.arc()
                && self.carried() == other.carried()
                && self.shared_handle() == other.shared_handle()),
            self.carried().is_some() ==> !self.shared_handle(),
            other.carried().is_some() ==> !other.shared_handle(),
    {}

    /// Reflexivity of `same_handle_as`.
    pub proof fn same_handle_refl(&self)
        ensures self.same_handle_as(self),
    {}

    /// Symmetry of `same_handle_as`.
    pub proof fn same_handle_sym(&self, other: &Self)
        requires self.same_handle_as(other),
        ensures other.same_handle_as(self),
    {}

    /// Transitivity of `same_handle_as`.
    pub proof fn same_handle_trans(&self, mid: &Self, other: &Self)
        requires self.same_handle_as(mid), mid.same_handle_as(other),
        ensures self.same_handle_as(other),
    {}

    /// Preserves `Queue::consumer_here` and `Queue::issued_consumer` across operations on `&mut self`.
    pub proof fn same_handle_preserves_consumer<P: Role>(
        &self, other: &Self, queue: &Queue<T, P, C, S>,
    )
        requires self.same_handle_as(other),
        ensures
            queue.consumer_here(self) == queue.consumer_here(other),
            queue.issued_consumer(self) == queue.issued_consumer(other),
    {
        queue.consumer_origin(self);
        queue.consumer_origin(other);
        queue.consumer_binding_fact(self);
        queue.consumer_binding_fact(other);
    }

    /// True when this consumer handle carries an active enrolled SPSC reader ready at `view`.
    pub closed spec fn spsc_attached_at(&self, view: ThreadView) -> bool {
        &&& self.arc().spsc_attached()
        &&& self.carries_enrolled_reader()
        &&& (self.spsc_idle_facts(view) || self.spsc_active_facts(view))
    }

    /// Publication registry identity of this SPSC consumer's queue.
    pub closed spec fn spsc_registry(&self) -> vstd::tokens::InstanceId {
        self.arc().spsc_registry_id()
    }

    /// Next logical FIFO ticket to be consumed by this SPSC consumer.
    pub closed spec fn spsc_ticket(&self) -> int {
        self.carried_reader().unwrap().physical()@.published
    }

    /// True when the consumer currently holds a peeked front item awaiting consumption.
    pub closed spec fn spsc_held_peek(&self) -> bool {
        match self.carried_spsc_active() {
            Some(active) => active.held.is_some(),
            None => self.carried_reader() matches Some(lease) && (
                lease.physical()@.front_parked
                || (lease.parking_receipt() matches Some(r) && r.mark().is_some())
            ),
        }
    }

    /// True when the front ticket is guaranteed visible to this consumer without racing a producer
    /// (either held from an earlier `peek`/`drain_while` stop, or republished after a `drain_to` refusal).
    pub closed spec fn spsc_front_ready(&self) -> bool {
        self.spsc_held_peek()
            || (self.carried_reader() matches Some(lease) && lease.physical()@.republished)
    }

    /// Value of the currently held active SPSC peeked front item, if any.
    pub closed spec fn spsc_held_item(&self) -> Option<T> {
        match self.carried_spsc_active() {
            Some(active) => match active.held {
                Some(hf) => Some(S::item(hf.front.claim.record().payload)),
                None => None,
            },
            None => None,
        }
    }

    /// A parked peek becomes active on checkout. An already active peek
    /// keeps its payload, and a republished front stays ready.
    pub open spec fn spsc_front_preserved(&self, prior: &Self) -> bool {
        &&& self.spsc_front_ready() == prior.spsc_front_ready()
        &&& self.spsc_held_peek() == prior.spsc_held_peek()
        &&& self.spsc_held_item().is_some() == prior.spsc_held_peek()
        &&& (prior.spsc_held_item().is_some() ==> self.spsc_held_item() == prior.spsc_held_item())
    }

    /// The publication left at the front by a single-consumer predicate stop.
    pub(in crate::queues) proof fn retained_spsc_front(
        tracked &self, view: ThreadView,
    ) -> (tracked receipt: SpscRollback<T, S>)
        requires self.spsc_attached_at(view), self.spsc_held_item().is_some(),
        ensures
            receipt.registry() == self.spsc_registry(),
            receipt.ticket() == self.spsc_ticket(),
            Some(receipt.item()) == self.spsc_held_item(),
            view.contains(receipt.published_view()),
    {
        let tracked active = self.spsc_active.borrow().tracked_borrow();
        let tracked hf = active.held.tracked_borrow();
        let ghost lease = self.reader@.unwrap();
        let ghost slots = crate::queues::core::assembly::spsc_active_slots(&*self.core, active.cursor);
        let tracked registry = self.core.borrow_spsc_invariant().1;
        S::spsc_parked_front_facts(
            slots, registry.id(), lease.physical()@.claim.unwrap(), view, hf.front,
        );
        ThreadView::contains_trans(view, hf.front.seen, hf.front.message.message);
        ThreadView::contains_trans(view, hf.front.message.message, hf.front.claim.record().message.message);
        SpscRollback::wrap(hf.front.claim.observe(registry))
    }

    /// Ties a currently held active SPSC peeked front item to the matching [`SpscEnqueue`] publication.
    pub proof fn spsc_held_agrees_with(
        tracked &self,
        tracked enq: &SpscEnqueue<T, S>,
        view: ThreadView,
    )
        requires
            self.spsc_attached_at(view),
            self.spsc_held_item().is_some(),
            self.spsc_registry() == enq.registry(),
            self.spsc_ticket() == enq.ticket(),
        ensures
            self.spsc_held_item() == Some(enq.item()),
    {
        let tracked active = self.spsc_active.borrow().tracked_borrow();
        let tracked hf = active.held.tracked_borrow();
        let ghost lease = self.reader@.unwrap();
        let ghost slots = crate::queues::core::assembly::spsc_active_slots(&*self.core, active.cursor);
        S::spsc_parked_front_claim_facts(
            slots, self.core.spsc_registry_id(), lease.physical()@.claim.unwrap(), view, hf.front,
        );
        let tracked enq_inner = enq.borrow_inner();
        hf.front.claim.agrees_with(enq_inner);
    }

    /// Matches `pass` against this consumer handle's underlying queue checkout token.
    pub closed spec fn checkout_matches(&self, pass: Checkout) -> bool {
        pass.id() == self.arc().role_fields().consumer_flag().checkout_id()
    }

    /// Ties a release receipt from `release_claim` to this consumer handle's queue.
    pub closed spec fn matches_release(&self, receipt: &FlagReleased) -> bool {
        &&& receipt.flag() == self.arc().role_fields().consumer_flag().id()
        &&& receipt.history() == self.arc().role_fields().consumer_flag().release_history()
    }

    /// Transfers `matches_release` from a consumer handle to its owning queue.
    pub proof fn release_matches_queue<P: Role>(
        &self,
        queue: &Queue<T, P, C, S>,
        receipt: &FlagReleased,
    )
        requires
            queue.consumer_here(self),
            self.matches_release(receipt),
        ensures
            queue.consumer_released(receipt),
    {}

    /// Transfers SPSC reader progress `(spsc_ticket, spsc_held_peek, spsc_front_ready)` across an
    /// exclusive `release_claim -> try_consumer` handoff.
    pub proof fn received_spsc_release<P: Role>(
        tracked &self,
        queue: &Queue<T, P, C, S>,
        tracked release: &FlagReleased,
        pass: Checkout,
        returned: Checkout,
        view: ThreadView,
    )
        requires
            queue.consumer_here(self),
            queue.consumer_released(release),
            queue.took_reservation(pass, returned, self),
            self.carries_ready_reader(),
            self.can_release(view),
            release.spsc_progress().is_some(),
            pass@ matches Some((stamp, _)) && stamp == release.stamp(),
        ensures
            ({
                let (ticket, held, ready) = release.spsc_progress().unwrap();
                &&& self.spsc_ticket() == ticket
                &&& self.spsc_held_peek() == held
                &&& self.spsc_front_ready() == ready
            }),
            queue.consumer_checkout_token(returned),
            returned@.is_none(),
    {
        self.can_release_at(view);
        release.bind_stamp();
        let tracked right = self.custody.borrow().tracked_borrow();
        right.received_spsc_release(&queue.arc().role_fields().consumer_flag(), self.reader@, release);
    }

    pub(in crate::queues) proof fn expose_spsc_attached(&self, view: ThreadView)
        ensures
            self.spsc_attached_at(view) <==> (
                self.arc().spsc_attached()
                && self.carries_enrolled_reader()
                && (self.spsc_idle_facts(view) || self.spsc_active_facts(view))
            ),
            self.spsc_registry() == self.arc().spsc_registry_id(),
            self.carried_reader() matches Some(lease) ==> self.spsc_ticket() == lease.physical()@.published,
            self.spsc_held_peek() == match self.carried_spsc_active() {
                Some(active) => active.held.is_some(),
                None => self.carried_reader() matches Some(lease) && (
                    lease.physical()@.front_parked
                    || (lease.parking_receipt() matches Some(r) && r.mark().is_some())
                ),
            },
            self.spsc_front_ready() == (
                self.spsc_held_peek()
                || (self.carried_reader() matches Some(lease) && lease.physical()@.republished)
            ),
            self.spsc_held_item() == match self.carried_spsc_active() {
                Some(active) => match active.held {
                    Some(hf) => Some(S::item(hf.front.claim.record().payload)),
                    None => None,
                },
                None => None,
            },
    {}

    /// Monotonicity of `spsc_attached_at` under a later thread view.
    pub proof fn spsc_attached_later(&self, before: ThreadView, after: ThreadView)
        requires self.spsc_attached_at(before), after.contains(before),
        ensures
            self.spsc_attached_at(after),
            self.droppable(after),
            self.can_use(after),
            self.carries_enrolled_reader(),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        if self.spsc_idle_facts(before) {
            self.can_release_at(after);
            self.can_use_at(after);
        } else {
            let active = self.carried_spsc_active().unwrap();
            let lease = self.carried_reader().unwrap();
            crate::queues::core::assembly::spsc_consumer_active_later(
                &*self.arc(), active.cursor, active.held, lease.physical(), before, after,
                active.held matches Some(hf) && hf.word_loan.is_some(),
            );
            self.spsc_releasable_is(after);
            self.can_use_at(after);
        }
    }

    /// Combines a queue's `spsc_ready()` witness with a checked-out single consumer handle.
    pub proof fn attach_spsc_from_queue<P: Role>(
        &self, queue: &Queue<T, P, C, S>, view: ThreadView,
    )
        requires
            queue.spsc_ready(),
            queue.consumer_here(self),
            self.can_use(view),
            self.can_release(view),
            self.carries_enrolled_reader(),
            self.carries_ready_reader(),
        ensures
            self.spsc_attached_at(view),
            self.spsc_registry() == queue.spsc_registry(),
    {
        queue.bind_spsc_ready();
        queue.consumer_binding_fact(self);
        self.can_use_at(view);
        self.can_release_at(view);
        self.bind_reader_enrollment();
        self.carries_ready_reader_is();
        let ghost rid = self.arc().spsc_reader_id();
        self.arc().without_mc_excludes_mc_enrolled(rid);
        assert(self.arc().reader_enrolled(rid));
    }

    /// True when this single-consumer handle carries an active enrolled live-MP reader ready at `view`.
    pub closed spec fn mp_attached_at(&self, view: ThreadView) -> bool {
        &&& self.arc().mp_attached()
        &&& self.carries_enrolled_reader()
        &&& (self.mp_idle_facts(view) || self.mp_active_facts(view))
    }

    /// Next logical FIFO slot position to be consumed by this live-MP single consumer.
    pub closed spec fn mp_consumed(&self) -> int {
        match self.carried_mp_active() {
            Some(active) => active.cursor.head_tok@.gen_consumed,
            None => self.carried_reader().unwrap().physical()@.published,
        }
    }

    /// True when this live-MP single consumer currently holds a peeked front item awaiting consumption.
    pub closed spec fn mp_held_peek(&self) -> bool {
        match self.carried_mp_active() {
            Some(active) => active.held.is_some(),
            None => self.carried_reader() matches Some(lease) && lease.physical()@.front_parked,
        }
    }

    /// Value of the currently held active live-MP peeked front item, if any.
    pub closed spec fn mp_held_item(&self) -> Option<T> {
        match self.carried_mp_active() {
            Some(active) => match active.held {
                Some(h) => Some(h.meta.item),
                None => None,
            },
            None => None,
        }
    }

    /// Checkout exposes the payload of a parked peek and preserves the
    /// payload of a peek the reader already held.
    pub open spec fn mp_front_preserved(&self, prior: &Self) -> bool {
        &&& self.mp_held_peek() == prior.mp_held_peek()
        &&& self.mp_held_item().is_some() == prior.mp_held_peek()
        &&& (prior.mp_held_item().is_some() ==> self.mp_held_item() == prior.mp_held_item())
    }

    /// The caller holds the live reader cursor after a peek, poll, drain or transfer.
    pub closed spec fn mp_cursor_active(&self) -> bool {
        self.carried_mp_active().is_some()
    }

    pub(in crate::queues) proof fn expose_mp_cursor(&self)
        ensures self.mp_cursor_active() == self.carried_mp_active().is_some(),
    {}

    pub(in crate::queues) proof fn mp_size_head(
        tracked &self, view: ThreadView,
    ) -> (tracked pair: (Option<&crate::queues::consumer_reader::PhysicalReader>, Option<&ConsumerHeadTok>))
        requires self.mp_attached_at(view),
        ensures
            pair.0.is_some() != pair.1.is_some(),
            pair.0 matches Some(reader) ==> {
                &&& reader.id() == self.arc().mp_reader_id()
                &&& !reader@.loaned() && reader@.published == self.mp_consumed()
                &&& view.contains(reader@.seen)
            },
            pair.1 matches Some(tok) ==> {
                &&& tok.id() == self.arc().mp_live_shared().constant().consumer_id
                &&& tok@.head_pos == 2 * self.mp_consumed()
                &&& view.contains(tok@.head_view)
            },
    {
        if self.mp_cursor_active() {
            (None, Some(self.held_mp_head(view)))
        } else {
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            (&*self.core).expose_consumer_mode();
            let ghost rid = self.arc().mp_reader_id();
            self.arc().without_mc_excludes_mc_enrolled(rid);
            assert(self.arc().reader_enrolled(rid));
            let tracked lease = self.reader.borrow().tracked_borrow();
            let ghost flag = self.arc().role_fields().consumer_flag();
            let tracked reader = lease.borrow_physical(flag.id(), self.carried().unwrap().stamp());
            (Some(reader), None)
        }
    }

    pub(in crate::queues) proof fn held_mp_head(
        tracked &self, view: ThreadView,
    ) -> (tracked head: &ConsumerHeadTok)
        requires
            self.mp_attached_at(view),
            self.mp_cursor_active() || self.mp_held_item().is_some(),
        ensures
            head.id() == self.arc().mp_live_shared().constant().consumer_id,
            head@.head_pos == 2 * self.mp_consumed(),
            head@.gen_consumed == self.mp_consumed(),
            view.contains(head@.head_view),
            0 <= head@.head_pos,
    {
        let tracked active = self.mp_active.borrow().tracked_borrow();
        &active.cursor.head_tok
    }

    pub(in crate::queues) proof fn borrow_mp_held_receipt(
        tracked &self,
        view: ThreadView,
    ) -> (tracked receipt: &crate::queues::sp_access::verus::multi_producer::observations::PubReceipt<T>)
        requires
            self.mp_attached_at(view),
            self.mp_held_item().is_some(),
        ensures
            crate::queues::sp_access::verus::multi_producer::observations::pub_issued(
                *receipt, self.arc().mp_live_shared().constant().pub_log,
            ),
            receipt.1@.0 == self.mp_consumed(),
            Some(receipt.1@.3) == self.mp_held_item(),
            view.contains(receipt.1@.4),
    {
        let tracked active = self.mp_active.borrow().tracked_borrow();
        let tracked h = active.held.tracked_borrow();
        &h.meta.receipt
    }

    pub(in crate::queues) proof fn expose_mp_attached(&self, view: ThreadView)
        ensures
            self.mp_attached_at(view) <==> (
                self.arc().mp_attached()
                && self.carries_enrolled_reader()
                && (self.mp_idle_facts(view) || self.mp_active_facts(view))
            ),
            self.mp_consumed() == match self.carried_mp_active() {
                Some(active) => active.cursor.head_tok@.gen_consumed,
                None => self.carried_reader().unwrap().physical()@.published,
            },
            self.mp_held_peek() == match self.carried_mp_active() {
                Some(active) => active.held.is_some(),
                None => self.carried_reader() matches Some(lease) && lease.physical()@.front_parked,
            },
            self.mp_held_item() == match self.carried_mp_active() {
                Some(active) => match active.held {
                    Some(h) => Some(h.meta.item),
                    None => None,
                },
                None => None,
            },
    {}

    /// Monotonicity of `mp_attached_at` under a later thread view.
    pub proof fn mp_attached_later(&self, before: ThreadView, after: ThreadView)
        requires self.mp_attached_at(before), after.contains(before),
        ensures
            self.mp_attached_at(after),
            self.droppable(after),
            self.can_use(after),
            self.carries_enrolled_reader(),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        if self.mp_idle_facts(before) {
            self.can_release_at(after);
            self.can_use_at(after);
        } else {
            let active = self.carried_mp_active().unwrap();
            crate::queues::core::assembly::mp_protocol::mp_consumer_active_later(
                self.arc().mp_live_shared().constant(),
                self.arc().head_chunk_id(),
                active.cursor,
                active.held,
                before,
                after,
                active.held matches Some(h) && h.word_loan.is_some(),
            );
            self.mp_releasable_is(after);
            self.can_use_at(after);
        }
    }

    /// Combines a live-MP queue's `mp_ready()` witness with a checked-out single consumer handle.
    pub proof fn attach_mp_from_queue<P: Role>(
        &self, queue: &Queue<T, P, C, S>, view: ThreadView,
    )
        requires
            queue.mp_ready(),
            queue.consumer_here(self),
            self.can_use(view),
            self.can_release(view),
            self.carries_enrolled_reader(),
            self.carries_ready_reader(),
        ensures
            self.mp_attached_at(view),
    {
        queue.bind_mp_ready();
        queue.consumer_binding_fact(self);
        self.can_use_at(view);
        self.can_release_at(view);
        self.bind_reader_enrollment();
        self.carries_ready_reader_is();
        let ghost rid = self.arc().mp_reader_id();
        self.arc().without_mc_excludes_mc_enrolled(rid);
        assert(self.arc().reader_enrolled(rid));
    }

}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Borrows the actual writer's core under its original growing startup.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified callers carry the original growing permissions"
    )]
    #[verus_spec(core =>
        with Ghost(max): Ghost<usize>, Tracked(start): Tracked<&GrowingStart<T, S>>
        requires self.arc().starts_growing(true, max, *start),
        ensures *core == *self.arc(), core.starts_growing(true, max, *start),
    )]
    pub(in crate::queues) fn growing_core(&self) -> &Core<T, S> {
        proof! { self.bind_arc(); }
        &self.core
    }

    /// Borrows the underlying core for verified internal multi-producer schedules.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "verified internal schedules borrow the core directly"
    )]
    #[verus_spec(core =>
        ensures *core == *self.arc(),
    )]
    pub(in crate::queues) fn mp_core(&self) -> &Core<T, S> {
        proof! { self.bind_arc(); }
        &self.core
    }
}
