// verus: proven
//! Proof receipt types for public single-consumer operations.

#[cfg(verus_keep_ghost)]
use super::{Consumer, Multi, Role, SpscEnqueue};
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::spsc_ops_types::{SpscClaimed, SpscRetained};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::EmptyObservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::release_marks::passed_set as Passes;
use crate::queues::{RemovedPosition, SpscEmptyObs};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::ElementToken;
#[cfg(verus_keep_ghost)]
use vstd::tokens::UniqueElementToken;

verus! {

broadcast use group_thread_view_axioms;

/// Authenticated proof witness that a single-consumer operation observed an unpublished front
/// at `ticket()` from a thread view `observed_from()` containing the caller's pre-call view.
#[allow(dead_code, reason = "proof-only empty observation erased from native builds")]
pub tracked struct SpscEmptyFront {
    tracked inner: SpscEmptyObs,
}

impl SpscEmptyFront {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner.ticket()
    }

    pub closed spec fn observed_from(&self) -> ThreadView {
        self.inner.observed_from()
    }

    pub(in crate::queues) proof fn wrap(tracked inner: EmptyObservation) -> (tracked witness: Self)
        ensures
            witness.registry() == inner.registry(),
            witness.ticket() == inner.ticket(),
            witness.observed_from() == inner.observed_from(),
    {
        Self { inner }
    }

    /// An earlier hit at the same ticket suffices even if the writer is gone.
    pub proof fn excludes_retained<T, S: SlotStorage<T>>(
        tracked &self, tracked hit: &SpscRollback<T, S>,
    )
        requires self.registry() == hit.registry(), self.ticket() == hit.ticket(),
        ensures !self.observed_from().contains(hit.published_view()),
    {
        self.inner.excludes_retained(&hit.inner);
    }

    /// An empty observation at `ticket` rules out `observed_from()` covering `enq.published_view()`.
    pub proof fn excludes_published<T, S: SlotStorage<T>>(
        tracked &self,
        tracked enq: &SpscEnqueue<T, S>,
    )
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.ticket(),
        ensures
            !self.observed_from().contains(enq.published_view()),
    {
        let tracked enq_inner = enq.borrow_inner();
        self.inner.excludes_published(enq_inner);
    }

    /// Rules out `None` / early-empty stop whenever `viewer` already covers `enq.published_view()`.
    pub proof fn excludes_visible<T, S: SlotStorage<T>>(
        tracked &self,
        tracked enq: &SpscEnqueue<T, S>,
        viewer: ThreadView,
    )
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.ticket(),
            self.observed_from().contains(viewer),
        ensures
            !viewer.contains(enq.published_view()),
    {
        self.excludes_published(enq);
        if viewer.contains(enq.published_view()) {
            ThreadView::contains_trans(self.observed_from(), viewer, enq.published_view());
        }
    }
}

/// Ghost callback trace recorded by `Consumer<T, Single, S>::drain_while`.
#[allow(dead_code, reason = "proof-only callback trace erased from native builds")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(G)]
pub ghost struct SpscDrainTrace<T, F, G> {
    pub deliveries: Seq<(F, T, F)>,
    pub checked: Seq<(G, T, bool, G)>,
}

impl<T, F, G: FnMut(&T) -> bool> SpscDrainTrace<T, F, G> {
    /// Checks follow the deliveries in order. A stop identifies the first undelivered front.
    #[verifier::prophetic]
    pub open spec fn checked_prefix(&self, stop: G, count: u64) -> bool {
        forall |i: int| 0 <= i < self.checked.len() ==> {
            let c = #[trigger] self.checked[i];
            &&& c.0 == if i == 0 { stop } else { self.checked[i - 1].3 }
            &&& c.0 == stop
            &&& c.3 == stop
            &&& c.2 == (i == count as int)
            &&& (exists |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2))
            &&& (i < count as int ==> c.1 == self.deliveries[i].1)
        }
    }
}

/// Ghost callback trace recorded by `Consumer<T, Single, S>::{drain, drain_all}`.
#[allow(dead_code, reason = "proof-only callback trace erased from native builds")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(F)]
pub ghost struct SpscConsumeTrace<T, F> {
    pub deliveries: Seq<(F, T, F)>,
}

/// Ghost callback trace recorded by `Consumer<T, Single, S>::drain_to_inspect`.
#[allow(dead_code, reason = "proof-only callback trace erased from native builds")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(I)]
pub ghost struct SpscInspectTrace<T, I> {
    pub inspected: Seq<(I, T, I)>,
}

/// Proof receipt witnessing that a single-consumer `poll`, `drain`, `drain_to`, `clear`, or
/// `QueuedBatch::next` removed `item` at `ticket`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscDequeue<T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<T>,
    tracked inner: SpscClaimed<S>,
    #[allow(dead_code, reason = "only the proof reads the shared removal position")]
    tracked removal: Option<RemovedPosition>,
}

impl<T, S: SlotStorage<T>> super::Producer<T, super::Single, S> {
    /// Invariant opened when checking a receipt against this writer's next ticket.
    pub closed spec fn spsc_slot_namespace(&self) -> int {
        crate::queues::core::assembly::activation::bounded_slot_namespace()
    }
}

proof fn writer_bounds_observation<T, S: SlotStorage<T>>(
    tracked producer: &super::Producer<T, super::Single, S>, tracked claim: &SpscRetained<S>,
    tracked credit: vstd::invariant::OpenInvariantCredit, view: ThreadView,
)
    requires
        producer.spsc_attached_at(view),
        claim.registry() == producer.spsc_registry(),
    ensures 0 <= claim.record().ticket < producer.spsc_ticket(),
    opens_invariants [crate::queues::core::assembly::activation::bounded_slot_namespace()]
{
    producer.bind_arc();
    producer.expose_spsc_attached(view);
    producer.bind_custody();
    producer.bind_writer_enrollment();
    let tracked lease = producer.writer.borrow().tracked_borrow();
    let flag = producer.arc().role_fields().producer_flag();
    let role = producer.custody@.unwrap();
    lease.valid_progress(flag.id(), role.stamp());
    (&*producer.core).authenticate_writer_and_claim(lease.borrow_progress(), Some(claim), credit);
}

proof fn writer_bounds_claim<T, S: SlotStorage<T>>(
    tracked producer: &super::Producer<T, super::Single, S>, tracked claim: &SpscClaimed<S>,
    tracked credit: vstd::invariant::OpenInvariantCredit, view: ThreadView,
)
    requires
        producer.spsc_attached_at(view),
        claim.registry() == producer.spsc_registry(),
    ensures 0 <= claim.record().ticket < producer.spsc_ticket(),
    opens_invariants [crate::queues::core::assembly::activation::bounded_slot_namespace()]
{
    producer.bind_arc();
    producer.expose_spsc_attached(view);
    let tracked (_, registry) = (&*producer.core).borrow_spsc_invariant();
    let tracked hit = claim.observe(registry);
    writer_bounds_observation(producer, &hit, credit, view);
}

impl<T, S: SlotStorage<T>> SpscDequeue<T, S> {
    /// A successful shared poll or drain crossed this position while
    /// holding the consumer claim.
    pub closed spec fn removed_by<C: Role>(&self, consumer: &Consumer<T, C, S>) -> bool {
        self.removal matches Some(p) && p.instance_id() == consumer.arc().claim_history()
            && p.element() == self.ticket()
    }

    /// Independent consumers cannot both remove the same occurrence.
    pub proof fn distinct_removals(
        tracked &mut self, tracked other: &Self,
        first: &Consumer<T, Multi, S>, second: &Consumer<T, Multi, S>,
    )
        requires
            first.same_handle_as(second),
            old(self).removed_by(first),
            other.removed_by(second),
        ensures
            *final(self) == *old(self),
            old(self).ticket() != other.ticket(),
    {
        first.bind_same_handle(second);
        self.removal.tracked_borrow_mut().unique(other.removal.tracked_borrow());
    }

    pub(in crate::queues) proof fn record_removal<C: Role>(
        tracked &mut self, consumer: &Consumer<T, C, S>, tracked position: RemovedPosition,
    )
        requires
            position.instance_id() == consumer.arc().claim_history(),
            position.element() == old(self).ticket(),
        ensures
            final(self).removed_by(consumer),
            final(self).ticket() == old(self).ticket(),
            final(self).item() == old(self).item(),
            final(self).published_view() == old(self).published_view(),
            final(self).registry() == old(self).registry(),
    {
        self.removal = Some(position);
    }

    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner.record().ticket
    }

    pub closed spec fn item(&self) -> T {
        S::item(self.inner.record().payload)
    }

    /// The original slot release, including when a refused transfer republished the item.
    pub closed spec fn published_view(&self) -> ThreadView {
        self.inner.record().message.message
    }

    pub(in crate::queues) proof fn wrap(tracked inner: SpscClaimed<S>) -> (tracked receipt: Self)
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
            receipt.published_view() == inner.record().message.message,
    {
        Self { phantom: core::marker::PhantomData, inner, removal: None }
    }

    /// A live exclusive writer fixes the next unissued ticket, including after a chunk change.
    pub proof fn before_writer(
        tracked &self, tracked producer: &super::Producer<T, super::Single, S>,
        tracked credit: vstd::invariant::OpenInvariantCredit, view: ThreadView,
    )
        requires
            producer.spsc_attached_at(view),
            self.registry() == producer.spsc_registry(),
        ensures 0 <= self.ticket() < producer.spsc_ticket(),
        opens_invariants [producer.spsc_slot_namespace()]
    {
        writer_bounds_claim(producer, &self.inner, credit, view);
    }

    /// Ties a dequeued item at `ticket` to the matching [`SpscEnqueue`] publication.
    pub proof fn agrees_with(tracked &self, tracked enq: &SpscEnqueue<T, S>)
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.ticket(),
        ensures
            self.item() == enq.item(),
            self.published_view() == enq.published_view(),
    {
        let tracked enq_inner = enq.borrow_inner();
        self.inner.agrees_with(enq_inner);
    }
}

/// The publication observed by a shared reader or retained when a destination refused it.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscRollback<T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<(T, S)>,
    tracked inner: SpscRetained<S>,
}

impl<T, S: SlotStorage<T>> SpscRollback<T, S> {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId { self.inner.registry() }
    pub closed spec fn ticket(&self) -> int { self.inner.record().ticket }
    pub closed spec fn item(&self) -> T { S::item(self.inner.record().payload) }
    pub closed spec fn published_view(&self) -> ThreadView { self.inner.record().message.message }

    pub(in crate::queues) proof fn wrap(
        tracked inner: SpscRetained<S>,
    ) -> (tracked receipt: Self)
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
            receipt.published_view() == inner.record().message.message,
    {
        Self { phantom: core::marker::PhantomData, inner }
    }

    /// An observed publication precedes the attached writer.
    pub proof fn before_writer(
        tracked &self, tracked producer: &super::Producer<T, super::Single, S>,
        tracked credit: vstd::invariant::OpenInvariantCredit, view: ThreadView,
    )
        requires
            producer.spsc_attached_at(view),
            self.registry() == producer.spsc_registry(),
        ensures 0 <= self.ticket() < producer.spsc_ticket(),
        opens_invariants [producer.spsc_slot_namespace()]
    {
        writer_bounds_observation(producer, &self.inner, credit, view);
    }

    /// Matches the original enqueue receipt even after the writer has been replaced.
    pub proof fn agrees_with(tracked &self, tracked enq: &SpscEnqueue<T, S>)
        requires self.registry() == enq.registry(), self.ticket() == enq.ticket(),
        ensures self.item() == enq.item(), self.published_view() == enq.published_view(),
    {
        self.inner.agrees_with(enq.borrow_inner());
    }

    /// A later removal can use this witness directly, without the writer or its receipts.
    pub proof fn agrees_with_dequeue(tracked &self, tracked deq: &SpscDequeue<T, S>)
        requires self.registry() == deq.registry(), self.ticket() == deq.ticket(),
        ensures self.item() == deq.item(), self.published_view() == deq.published_view(),
    {
        self.inner.agrees_with_claim(&deq.inner);
    }
}

/// Borrowed proof receipt witnessing that a single-consumer `peek` observed `item` at `ticket`.
#[allow(dead_code, reason = "proof-only receipt erased from native builds")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SpscPeek<'a, T, S: SlotStorage<T>> {
    phantom: core::marker::PhantomData<T>,
    tracked inner: &'a SpscClaimed<S>,
    tracked observed: SpscRollback<T, S>,
}

impl<'a, T, S: SlotStorage<T>> SpscPeek<'a, T, S> {
    pub closed spec fn registry(&self) -> vstd::tokens::InstanceId {
        self.inner.registry()
    }

    pub closed spec fn ticket(&self) -> int {
        self.inner.record().ticket
    }

    pub closed spec fn item(&self) -> T {
        S::item(self.inner.record().payload)
    }

    pub closed spec fn observation(&self) -> SpscRollback<T, S> {
        self.observed
    }

    /// Keeps the publication witness after the borrowed front has been released.
    pub proof fn into_observation(tracked self) -> (tracked out: SpscRollback<T, S>)
        ensures out == self.observation(),
    {
        self.observed
    }

    pub(in crate::queues) proof fn wrap(
        tracked inner: &'a SpscClaimed<S>,
        tracked registry: &crate::queues::verus::publication_registry::PublicationInstance,
    ) -> (tracked receipt: Self)
        requires inner.registry() == registry.id(),
        ensures
            receipt.registry() == inner.registry(),
            receipt.ticket() == inner.record().ticket,
            receipt.item() == S::item(inner.record().payload),
            receipt.observation().registry() == receipt.registry(),
            receipt.observation().ticket() == receipt.ticket(),
            receipt.observation().item() == receipt.item(),
            receipt.observation().published_view() == inner.record().message.message,
    {
        let tracked observed = SpscRollback::wrap(inner.observe(registry));
        Self { phantom: core::marker::PhantomData, inner, observed }
    }

    /// A live exclusive writer fixes the next unissued ticket, including after a chunk change.
    pub proof fn before_writer(
        tracked &self, tracked producer: &super::Producer<T, super::Single, S>,
        tracked credit: vstd::invariant::OpenInvariantCredit, view: ThreadView,
    )
        requires
            producer.spsc_attached_at(view),
            self.registry() == producer.spsc_registry(),
        ensures 0 <= self.ticket() < producer.spsc_ticket(),
        opens_invariants [producer.spsc_slot_namespace()]
    {
        writer_bounds_claim(producer, self.inner, credit, view);
    }

    /// Ties a peeked item at `ticket` to the matching [`SpscEnqueue`] publication.
    pub proof fn agrees_with(tracked &self, tracked enq: &SpscEnqueue<T, S>)
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.ticket(),
        ensures
            self.item() == enq.item(),
    {
        let tracked enq_inner = enq.borrow_inner();
        self.inner.agrees_with(enq_inner);
    }
}

pub(in crate::queues) proof fn wrap_dequeue_map<T, S: SlotStorage<T>>(
    tracked raw: Map<int, SpscClaimed<S>>,
    len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
) -> (tracked wrapped: Map<int, SpscDequeue<T, S>>)
    requires
        0 <= len,
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let c = #[trigger] raw[i];
            &&& c.registry() == reg
            &&& c.record().ticket == base_ticket + i
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let d = #[trigger] wrapped[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
            &&& d.item() == S::item(raw[i].record().payload)
            &&& d.published_view() == raw[i].record().message.message
        },
{
    wrap_spsc_batch(None, raw, len, reg, base_ticket, None)
}

pub(in crate::queues) proof fn wrap_spsc_batch<T, S: SlotStorage<T>>(
    consumer: Option<&Consumer<T, Multi, S>>,
    tracked raw: Map<int, SpscClaimed<S>>,
    len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
    tracked passed: Option<Passes>,
) -> (tracked wrapped: Map<int, SpscDequeue<T, S>>)
    requires
        passed matches Some(set) ==> {
            &&& consumer.is_some()
            &&& set.instance_id() == consumer.unwrap().arc().claim_history()
            &&& forall |p: int| base_ticket <= p < base_ticket + len ==> #[trigger] set.contains(p)
        },
        0 <= len,
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let c = #[trigger] raw[i];
            &&& c.registry() == reg
            &&& c.record().ticket == base_ticket + i
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let d = #[trigger] wrapped[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
            &&& d.item() == S::item(raw[i].record().payload)
            &&& d.published_view() == raw[i].record().message.message
            &&& (passed.is_some() ==> d.removed_by(consumer.unwrap()))
        },
    decreases len,
{
    if len == 0 {
        Map::tracked_empty()
    } else {
        let tracked mut rest = raw;
        let tracked last = rest.tracked_remove(len - 1);
        let tracked mut passed = passed;
        let tracked mut deq = SpscDequeue::wrap(last);
        if passed.is_some() {
            let tracked position = passed.tracked_borrow_mut().remove(base_ticket + len - 1);
            deq.record_removal(consumer.unwrap(), position);
        }
        let tracked mut out = wrap_spsc_batch(consumer, rest, len - 1, reg, base_ticket, passed);
        out.tracked_insert(len - 1, deq);
        out
    }
}

pub(in crate::queues) proof fn append_dequeue_map<T, S: SlotStorage<T>>(
    tracked first: &mut Map<int, SpscDequeue<T, S>>,
    first_len: int,
    tracked second: Map<int, SpscDequeue<T, S>>,
    second_len: int,
    reg: vstd::tokens::InstanceId,
    base_ticket: int,
)
    requires
        0 <= first_len,
        0 <= second_len,
        forall |i: int| #[trigger] old(first).contains_key(i) <==> 0 <= i < first_len,
        forall |i: int| 0 <= i < first_len ==> {
            let d = #[trigger] old(first)[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
        },
        forall |i: int| #[trigger] second.contains_key(i) <==> 0 <= i < second_len,
        forall |i: int| 0 <= i < second_len ==> {
            let d = #[trigger] second[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + first_len + i
        },
    ensures
        forall |i: int| 0 <= i < first_len ==> final(first)[i] == old(first)[i],
        forall |i: int| 0 <= i < second_len ==> final(first)[first_len + i] == second[i],
        forall |i: int| #[trigger] final(first).contains_key(i) <==> 0 <= i < first_len + second_len,
        forall |i: int| 0 <= i < first_len + second_len ==> {
            let d = #[trigger] final(first)[i];
            &&& d.registry() == reg
            &&& d.ticket() == base_ticket + i
        },
    decreases second_len,
{
    if second_len > 0 {
        let tracked mut rest = second;
        let tracked last = rest.tracked_remove(second_len - 1);
        append_dequeue_map(first, first_len, rest, second_len - 1, reg, base_ticket);
        let ghost prefix = *first;
        first.tracked_insert(first_len + second_len - 1, last);
        assert forall |i: int| 0 <= i < second_len implies final(first)[first_len + i] == second[i] by {
            if i < second_len - 1 {
                assert(prefix[first_len + i] == rest[i]);
            }
        };
    }
}

pub(in crate::queues) proof fn append_dequeue_map_increasing<T, S: SlotStorage<T>>(
    tracked first: &mut Map<int, SpscDequeue<T, S>>,
    first_len: int,
    tracked second: Map<int, SpscDequeue<T, S>>,
    second_len: int,
    reg: vstd::tokens::InstanceId,
    second_base: int,
)
    requires
        0 <= first_len,
        0 <= second_len,
        forall |i: int| #[trigger] old(first).contains_key(i) <==> 0 <= i < first_len,
        forall |i: int| 0 <= i < first_len ==> (#[trigger] old(first)[i]).registry() == reg,
        forall |i: int, j: int| 0 <= i < j < first_len ==>
            (#[trigger] old(first)[i]).ticket() < (#[trigger] old(first)[j]).ticket(),
        first_len > 0 && second_len > 0 ==> old(first)[first_len - 1].ticket() < second_base,
        forall |i: int| #[trigger] second.contains_key(i) <==> 0 <= i < second_len,
        forall |i: int| 0 <= i < second_len ==> {
            let d = #[trigger] second[i];
            &&& d.registry() == reg
            &&& d.ticket() == second_base + i
        },
    ensures
        forall |i: int| #[trigger] final(first).contains_key(i) <==> 0 <= i < first_len + second_len,
        forall |i: int| 0 <= i < first_len ==> final(first)[i] == old(first)[i],
        forall |i: int| 0 <= i < second_len ==> final(first)[first_len + i] == second[i],
        forall |i: int| 0 <= i < first_len + second_len ==> (#[trigger] final(first)[i]).registry() == reg,
        forall |i: int, j: int| 0 <= i < j < first_len + second_len ==>
            (#[trigger] final(first)[i]).ticket() < (#[trigger] final(first)[j]).ticket(),
    decreases second_len,
{
    if second_len > 0 {
        let ghost orig_first = *first;
        let tracked mut rest = second;
        let tracked last = rest.tracked_remove(second_len - 1);
        append_dequeue_map_increasing(first, first_len, rest, second_len - 1, reg, second_base);
        let ghost before_ins = *first;
        first.tracked_insert(first_len + second_len - 1, last);
        assert forall |i: int| 0 <= i < second_len implies final(first)[first_len + i] == second[i] by {
            if i < second_len - 1 {
                assert(before_ins[first_len + i] == rest[i]);
            }
        };
        assert forall |i: int, j: int| 0 <= i < j < first_len + second_len implies
            (#[trigger] final(first)[i]).ticket() < (#[trigger] final(first)[j]).ticket() by {
            if j == first_len + second_len - 1 {
                assert(final(first)[j] == last);
                if i < first_len {
                    if i < first_len - 1 {
                        assert(orig_first[i].ticket() < orig_first[first_len - 1].ticket());
                    }
                    assert(orig_first[first_len - 1].ticket() < second_base);
                } else {
                    let k = i - first_len;
                    assert(before_ins[first_len + k] == rest[k]);
                    assert(final(first)[i].ticket() == second_base + k);
                }
            } else {
                assert(before_ins[i].ticket() < before_ins[j].ticket());
            }
        };
    }
}

} // verus!
