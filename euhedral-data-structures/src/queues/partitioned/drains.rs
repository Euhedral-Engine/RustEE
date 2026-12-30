// verus: proven
use super::super::partition_traversal::PartitionEvent;
use super::super::partition_traversal::{
    PartitionDrain, PartitionResult, drain_partitions, drain_partitions_from_zero,
};
#[cfg(verus_keep_ghost)]
use super::super::partition_traversal::{
    callbacks_follow, drain_effects, drain_visits, not_visited, visits_select,
};
#[cfg(verus_keep_ghost)]
use super::trusted::consume_handoffs;
use super::trusted::{
    CallbackHistory, CallbackReceipt, DispatchHistory, drain_multi, drain_single,
};
use super::{Consumer, Multi, Role, Single, SlotStorage, TaggedSlot};
use crate::atomics::Leaving;
#[cfg(verus_keep_ghost)]
use crate::atomics::LeavingHandle;
use crate::queues::consumer_claim::{Checkout, McIdle};
use crate::queues::core::assembly::drain_guard::DrainGuard;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::drain_guard::Payment;
use crate::queues::erased_queue_types::Payments;
#[cfg(verus_keep_ghost)]
use crate::queues::partitioned::DrainCredits;
use crate::queues::{MpPublications, PartitionBatch};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::resource::frac::FracGhost;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

spec fn funded<T, S: SlotStorage<T>>(
    readers: Seq<Consumer<T, Single, S>>, credits: Map<int, DrainCredits>, count: InstanceId,
) -> bool {
    forall |k: int| 0 <= k < readers.len() ==> {
        &&& #[trigger] credits.contains_key(k)
        &&& credits[k].matches_reader(&readers[k], count)
    }
}

spec fn holds<T, S: SlotStorage<T>, D: DrainGuard>(
    guard: &D, readers: Seq<Consumer<T, Single, S>>, payments: Payments,
) -> bool {
    &&& guard.valid()
    &&& guard.target().is_some() == payments.value.is_some()
    &&& payments.value matches Some((handle, credits)) ==> {
        &&& handle.id() == guard.target().unwrap().1
        &&& funded(readers, credits, guard.target().unwrap().0)
    }
}

broadcast use group_thread_view_axioms;

type Visits<P> = Seq<(usize, PartitionEvent<P>)>;
type Batches<T, S> = Map<int, PartitionBatch<T, S>>;
type Prefixes<T> = Option<Map<int, MpPublications<T>>>;
type SharedOrigin<T> = (ThreadView, Prefixes<T>, Option<Map<int, McIdle>>);

pub open spec fn borrowed_prefixes<T>(
    prefixes: Option<&Map<int, MpPublications<T>>>,
) -> Prefixes<T> {
    if let Some(map) = prefixes { Some(*map) } else { None }
}

#[verifier::prophetic]
pub open spec fn all_delivered<T, S: SlotStorage<T>, C: FnMut(T)>(
    batches: Batches<T, S>, consume: C,
) -> bool {
    forall |k: int| #[trigger] batches.contains_key(k) ==>
        batches[k].delivered(consume) && batches[k].stopped.is_none()
}

pub open spec fn prefix_at<T>(prefixes: Prefixes<T>, k: int) -> Option<MpPublications<T>> {
    if prefixes.is_some() && prefixes.unwrap().contains_key(k) {
        Some(prefixes.unwrap()[k])
    } else {
        None
    }
}

/// Appending one visit removes exactly that index from the unvisited set.
proof fn append_visit<P>(
    prior: Visits<P>, partition: usize, event: PartitionEvent<P>,
)
    ensures
        forall |k: int| #[trigger] not_visited(prior.push((partition, event)), k)
            == (k != partition as int && not_visited(prior, k)),
{
    let next = prior.push((partition, event));
    assert forall |k: int| #[trigger] not_visited(next, k)
        == (k != partition as int && not_visited(prior, k)) by {
        if not_visited(next, k) {
            assert(next[prior.len() as int] == (partition, event));
            assert forall |j: int| 0 <= j < prior.len() implies (#[trigger] prior[j]).0 != k by {
                assert(prior[j] == next[j]);
            }
        } else if k != partition as int && not_visited(prior, k) {
            assert forall |j: int| 0 <= j < next.len() implies (#[trigger] next[j]).0 != k by {
                if j < prior.len() {
                    assert(prior[j] == next[j]);
                }
            }
        }
    }
}

/// Each batch belongs to the actual selected reader. A later visit can only
/// extend the view at which that reader was last observed.
pub open spec fn drained_visits<T, R: Role, S: SlotStorage<T>>(
    prior: Seq<Consumer<T, R, S>>, next: Seq<Consumer<T, R, S>>,
    visits: Visits<Consumer<T, R, S>>, batches: Batches<T, S>,
    before: ThreadView, after: ThreadView, prefixes: Prefixes<T>,
) -> bool {
    &&& next.len() == prior.len()
    &&& after.contains(before)
    &&& (visits.len() == 0 ==> before == after)
    &&& (visits.len() > 0 ==> batches[visits.last().0 as int].after == after)
    &&& forall |k: int| #[trigger] batches.contains_key(k) == !not_visited(visits, k)
    &&& forall |k: int| 0 <= k < prior.len() && not_visited(visits, k)
        ==> #[trigger] next[k] == prior[k]
    &&& forall |j: int| 0 <= j < visits.len() ==> {
        let entry = #[trigger] visits[j];
        let k = entry.0 as int;
        let visit = batches[k];
        let prefix = prefix_at(prefixes, k);
        &&& k < prior.len()
        &&& visit.before == if j == 0 { before } else { batches[visits[j - 1].0 as int].after }
        &&& visit.before.contains(before)
        &&& after.contains(visit.after)
        &&& visit.observed(&prior[k], &next[k], entry.1.1, entry.1.2, prefix)
        &&& (!R::MULTI ==> {
            &&& (prior[k].spsc_attached_at(visit.before) ==> next[k].spsc_attached_at(after))
            &&& (prior[k].mp_attached_at(visit.before) ==> next[k].mp_attached_at(after))
        })
    }
}

/// Extend the receipt map with a visit to one previously unvisited reader.
/// All earlier receipts still describe the same cursor and publication.
proof fn append_batch<T, R: Role, S: SlotStorage<T>>(
    original: Seq<Consumer<T, R, S>>, prior: Seq<Consumer<T, R, S>>, next: Seq<Consumer<T, R, S>>,
    visits: Visits<Consumer<T, R, S>>, batches: Batches<T, S>, start: ThreadView, prefixes: Prefixes<T>,
    partition: usize, event: PartitionEvent<Consumer<T, R, S>>, batch: PartitionBatch<T, S>,
)
    requires
        partition < prior.len(),
        next.len() == prior.len(),
        forall |k: int| 0 <= k < prior.len() && k != partition as int ==> #[trigger] next[k] == prior[k],
        drained_visits(original, prior, visits, batches, start, batch.before, prefixes),
        not_visited(visits, partition as int),
        batch.after.contains(batch.before),
        batch.observed(&prior[partition as int], &next[partition as int], event.1, event.2,
            prefix_at(prefixes, partition as int)),
        !R::MULTI ==> {
            let k = partition as int;
            &&& (prior[k].spsc_attached_at(batch.before) ==> next[k].spsc_attached_at(batch.after))
            &&& (prior[k].mp_attached_at(batch.before) ==> next[k].mp_attached_at(batch.after))
        },
    ensures
        drained_visits(original, next, visits.push((partition, event)),
            batches.insert(partition as int, batch), start, batch.after, prefixes),
{
    hide(PartitionBatch::observed);
    let index = partition as int;
    let appended = visits.push((partition, event));
    let stored = batches.insert(index, batch);
    append_visit(visits, partition, event);
    assert(original[index] == prior[index]);
    ThreadView::contains_trans(batch.after, batch.before, start);
    ThreadView::contains_refl(batch.after);
    assert forall |k: int| #[trigger] stored.contains_key(k) == !not_visited(appended, k) by {
        assert(not_visited(appended, k) == (k != index && not_visited(visits, k)));
    }
    assert forall |j: int| 0 <= j < appended.len() implies {
        let entry = #[trigger] appended[j];
        let k = entry.0 as int;
        let visit = stored[k];
        &&& k < original.len()
        &&& visit.before == if j == 0 { start } else { stored[appended[j - 1].0 as int].after }
        &&& visit.before.contains(start)
        &&& batch.after.contains(visit.after)
        &&& visit.observed(&original[k], &next[k], entry.1.1, entry.1.2, prefix_at(prefixes, k))
        &&& (!R::MULTI ==> {
            &&& (original[k].spsc_attached_at(visit.before) ==> next[k].spsc_attached_at(batch.after))
            &&& (original[k].mp_attached_at(visit.before) ==> next[k].mp_attached_at(batch.after))
        })
    } by {
        if j > 0 {
            assert(appended[j-1] == visits[j-1]);
            assert(visits[j-1].0 != partition);
        }
        if j < visits.len() {
            let k = visits[j].0 as int;
            assert(appended[j] == visits[j]);
            assert(k != index);
            assert(prior[k] == next[k]);
            ThreadView::contains_trans(batch.after, batch.before, batches[k].after);
            if !R::MULTI && original[k].spsc_attached_at(batches[k].before) {
                next[k].spsc_attached_later(batch.before, batch.after);
            }
            if !R::MULTI && original[k].mp_attached_at(batches[k].before) {
                next[k].mp_attached_later(batch.before, batch.after);
            }
        } else {
            assert(appended[j] == (partition, event));
            if j > 0 {
                assert(visits.last() == visits[j - 1]);
            }
        }
    }
}

/// Every successful delivery invokes the supplied callback. A matching item
/// ends that partition's visit and is excluded from the delivered sequence.
#[verifier::prophetic]
pub open spec fn batch_callbacks<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    batches: Batches<T, S>, consume: C, stop: Option<F>,
) -> bool {
    forall |k: int| #[trigger] batches.contains_key(k) ==>
        batches[k].delivered(consume) && batches[k].tested(stop)
}

pub open spec fn returned_claims<T, S: SlotStorage<T>>(
    handles: Seq<Consumer<T, Multi, S>>, batches: Batches<T, S>,
    idle: Option<Map<int, McIdle>>, next: Option<Map<int, McIdle>>,
) -> bool {
    &&& idle.is_some() == next.is_some()
    &&& (idle matches Some(rights) ==> {
        &&& forall |k: int| #[trigger] next.unwrap().contains_key(k) == (0 <= k < handles.len())
        &&& forall |k: int| 0 <= k < handles.len() ==> {
            let returned = #[trigger] next.unwrap()[k];
            &&& handles[k].reserved_consumption(returned)
            &&& if batches.contains_key(k) {
                batches[k].reserved(&handles[k], rights[k], returned)
            } else {
                returned == rights[k]
            }
        }
    })
}


/// Each visit has one claim. Replacing it cannot change any other claim.
proof fn return_claim<T, S: SlotStorage<T>>(
    handles: Seq<Consumer<T, Multi, S>>, batches: Batches<T, S>,
    initial: Option<Map<int, McIdle>>, before: Option<Map<int, McIdle>>, after: Option<Map<int, McIdle>>,
    k: int, batch: PartitionBatch<T, S>,
)
    requires
        0 <= k < handles.len(),
        returned_claims(handles, batches, initial, before),
        !batches.contains_key(k),
        before.is_some() == after.is_some(),
        before matches Some(rights) ==> {
            let next = after.unwrap();
            &&& next.contains_key(k)
            &&& handles[k].reserved_consumption(next[k])
            &&& batch.reserved(&handles[k], rights[k], next[k])
            &&& (forall |j: int| j != k ==> #[trigger] next.contains_key(j) == rights.contains_key(j))
            &&& (forall |j: int| j != k && rights.contains_key(j) ==> #[trigger] next[j] == rights[j])
        },
    ensures returned_claims(handles, batches.insert(k, batch), initial, after),
{
    hide(PartitionBatch::reserved);
    if let Some(rights) = before {
        assert(rights[k] == initial.unwrap()[k]);
        let next = after.unwrap();
        let updated = batches.insert(k, batch);
        assert forall |j: int| 0 <= j < handles.len() implies {
            let token = #[trigger] next[j];
            &&& handles[j].reserved_consumption(token)
            &&& if updated.contains_key(j) {
                updated[j].reserved(&handles[j], initial.unwrap()[j], token)
            } else {
                token == initial.unwrap()[j]
            }
        } by {
            if j != k {
                assert(rights.contains_key(j));
                assert(next[j] == rights[j]);
            }
        }
    }
}

/// The consuming side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedConsumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) consumers: Vec<Consumer<T, C, S>>,
    pub(super) _identity: Ghost<FracGhost<()>>,
    pub(super) _views: (Ghost<Map<int, ViewSeen>>, Tracked<ViewSeen>),
    pub(super) _initial: Ghost<Seq<Consumer<T, C, S>>>,
}

pub type PartitionReceipt<P, C> = CallbackReceipt<C, Visits<P>>;
type DrainOutcome<T, S, P, C, F> = (
    u64, Tracked<PartitionReceipt<P, (C, Option<F>)>>, Tracked<Batches<T, S>>,
);
type ReservedOutcome<T, S, P, C, F> = (
    u64, Tracked<PartitionReceipt<P, (C, Option<F>)>>, Tracked<Batches<T, S>>, Tracked<Option<Map<int, McIdle>>>,
);

impl<T, R: Role, S: SlotStorage<T>> PartitionedConsumer<T, R, S> {
    pub open spec fn drained_scan(
        &self, next: &Self, visits: Visits<Consumer<T, R, S>>, batches: Batches<T, S>,
        before: ThreadView, after: ThreadView, prefixes: Prefixes<T>,
    ) -> bool {
        let joined = if visits.len() > 0 { batches[visits[0].0 as int].before } else { after };
        &&& after.contains(before)
        &&& joined.contains(before)
        &&& (!R::MULTI ==> joined.contains(self.checkout_view()) && after == next.checkout_view())
        &&& (R::MULTI ==> joined == before)
        &&& drained_visits(self.live_consumers(), next.live_consumers(), visits, batches, joined, after, prefixes)
    }
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct SingleDrainContext<'a, T, S: SlotStorage<T>, C, F, D: DrainGuard> {
    guard: D,
    _payments: Tracked<Payments>,
    consumers: &'a mut Vec<Consumer<T, Single, S>>,
    view: Tracked<ViewSeen>,
    #[allow(dead_code, reason = "only used in proofs")]
    initial: Ghost<Seq<Consumer<T, Single, S>>>,
    #[allow(dead_code, reason = "only used in proofs")]
    orig_view: Ghost<ThreadView>,
    _prior: Ghost<Seq<Consumer<T, Single, S>>>,
    _prefixes: Tracked<Option<&'a Map<int, MpPublications<T>>>>,
    _batches: Tracked<Batches<T, S>>,
    consume: C,
    stop: Option<F>,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct MultiDrainContext<'a, T, S: SlotStorage<T>, C, F> {
    consumers: &'a [Consumer<T, Multi, S>],
    _origin: Ghost<SharedOrigin<T>>,
    _prefixes: Tracked<Prefixes<T>>,
    _view: Tracked<ViewSeen>,
    _batches: Tracked<Batches<T, S>>,
    _extra: Tracked<Option<&'a Map<int, &'a Checkout>>>,
    _rights: Tracked<Option<Map<int, McIdle>>>,
    consume: C,
    stop: Option<F>,
}

impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard> PartitionDrain
    for SingleDrainContext<'a, T, S, C, F, D>
{
    type Partition = Consumer<T, Single, S>;
    type Callbacks = (C, Option<F>);
    type Item = T;
    type Anchor = (ThreadView, Seq<Self::Partition>, Prefixes<T>, D);

    closed spec fn held(&self) -> Option<int> {
        match self._payments@.value {
            Some((handle, _)) => Some(handle@.0 as int),
            None => None,
        }
    }

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.initial@
    }

    #[verifier::prophetic]
    closed spec fn future_partitions(&self) -> Seq<Self::Partition> {
        final(self.consumers)@
    }

    closed spec fn anchor(&self) -> Self::Anchor {
        (self.orig_view@, self._prior@, borrowed_prefixes(self._prefixes@), self.guard)
    }

    #[verifier::prophetic]
    closed spec fn recorded(&self, visits: Visits<Self::Partition>) -> bool {
        &&& drained_visits(self._prior@, self.consumers@, visits, self._batches@, self.orig_view@, self.view@@, borrowed_prefixes(self._prefixes@))
        &&& batch_callbacks(self._batches@, self.consume, self.stop)
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    open spec fn uses_predicate(callbacks: Self::Callbacks) -> bool {
        callbacks.1.is_some()
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        &&& holds(&self.guard, self.consumers@, self._payments@)
        &&& callbacks_ready::<T, C, F>(self.consume, self.stop)
        &&& self.consumers@.len() == self.initial@.len()
        &&& self.view@@.contains(self.orig_view@)
        &&& forall|i: int| 0 <= i < self.consumers@.len() ==> {
            &&& (#[trigger] self.consumers@[i]).same_handle_as(&self.initial@[i])
            &&& self.consumers@[i].requested_bounded_capacity().is_none()
            &&& self.initial@[i].requested_bounded_capacity().is_none()
            &&& (self.consumers@[i].spsc_attached_at(self.view@@)
                || self.consumers@[i].mp_attached_at(self.view@@))
        }
    }

    #[inline]
    fn take_partition(
        &mut self,
        partition: usize,
        limit: u64,
        _has_next_partition: bool,
        Ghost(prior): Ghost<Visits<Self::Partition>>,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, T>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<Self::Callbacks>>,
    ) -> PartitionResult<Self::Partition> {
        hide(PartitionBatch::observed);
        hide(PartitionBatch::delivered);
        hide(PartitionBatch::tested);
        hide(drained_visits);
        let ghost prior_consumers = self.consumers@;
        let ghost before_view = self.view@@;
        let ghost canonical = self.initial@[partition as int];
        proof {
            assert(self.partitions().contains(canonical));
        }
        let tracked known = if prefix_at(borrowed_prefixes(self._prefixes@), partition as int).is_some() {
            Some(self._prefixes.borrow().tracked_borrow().tracked_borrow(partition as int))
        } else { None };
        let tracked mut rest;
        let tracked mut payment;
        proof {
            if self._payments@.value.is_some() {
                let tracked (handle, mut credits) = self._payments.borrow_mut().value.tracked_take();
                assert(credits.contains_key(partition as int));
                let tracked credit = credits.tracked_remove(partition as int);
                assert(credit.matches_reader(&prior_consumers[partition as int], self.guard.target().unwrap().0));
                credit.explain(&prior_consumers[partition as int], self.guard.target().unwrap().0);
                payment = Payment { value: Some((handle, credit)) };
                rest = credits;
            } else {
                rest = Map::tracked_empty();
                payment = Payment { value: None };
            }
        }
        let (count, event, Tracked(batch)) = drain_single(
            &mut self.consumers[partition],
            Ghost(canonical),
            &self.guard, Tracked(&mut payment),
            &mut self.consume,
            &mut self.stop,
            limit,
            Tracked(self.view.borrow_mut()),
            Tracked(known),
            Tracked(history),
            Tracked(callbacks),
        );
        proof {
            if payment.value.is_some() {
                let tracked (handle, credit) = payment.value.tracked_unwrap();
                let count_id = self.guard.target().unwrap().0;
                credit.explain(&self.consumers@[partition as int], count_id);
                rest.tracked_insert(partition as int, credit);
                assert forall |k: int| 0 <= k < self.consumers@.len() implies {
                    &&& #[trigger] rest.contains_key(k)
                    &&& rest[k].matches_reader(&self.consumers@[k], count_id)
                } by {
                    if k != partition as int {
                        assert(old(self)._payments@.value.unwrap().1.contains_key(k));
                        assert(self.consumers@[k] == prior_consumers[k]);
                    }
                }
                self._payments.borrow_mut().value = Some((handle, rest));
            }
            let after_view = self.view@@;
            ThreadView::contains_trans(after_view, before_view, self.orig_view@);
            assert forall|i: int| 0 <= i < self.consumers@.len() implies {
                &&& (#[trigger] self.consumers@[i]).same_handle_as(&self.initial@[i])
                &&& self.consumers@[i].requested_bounded_capacity().is_none()
                &&& self.initial@[i].requested_bounded_capacity().is_none()
                &&& (self.consumers@[i].spsc_attached_at(after_view)
                    || self.consumers@[i].mp_attached_at(after_view))
            } by {
                if i != partition as int {
                    assert(self.consumers@[i] == prior_consumers[i]);
                    if self.consumers@[i].spsc_attached_at(before_view) {
                        self.consumers@[i].spsc_attached_later(before_view, after_view);
                    } else {
                        self.consumers@[i].mp_attached_later(before_view, after_view);
                    }
                }
            };
        }
        proof {
            append_batch(
                self._prior@, prior_consumers, self.consumers@, prior, self._batches@,
                self.orig_view@, borrowed_prefixes(self._prefixes@), partition, event@, batch,
            );
            self._batches.borrow_mut().tracked_insert(partition as int, batch);
        }
        (count, event)
    }
}

impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for MultiDrainContext<'a, T, S, C, F>
{
    type Partition = Consumer<T, Multi, S>;
    type Callbacks = (C, Option<F>);
    type Item = T;
    type Anchor = (SharedOrigin<T>, Option<&'a Map<int, &'a Checkout>>);

    closed spec fn held(&self) -> Option<int> { None }

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[verifier::prophetic]
    closed spec fn future_partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    closed spec fn anchor(&self) -> Self::Anchor {
        (self._origin@, self._extra@)
    }

    #[verifier::prophetic]
    closed spec fn recorded(&self, visits: Visits<Self::Partition>) -> bool {
        &&& drained_visits(self.consumers@, self.consumers@, visits, self._batches@, self._origin@.0, self._view@@, self._origin@.1)
        &&& batch_callbacks(self._batches@, self.consume, self.stop)
        &&& returned_claims(self.consumers@, self._batches@, self._origin@.2, self._rights@)
        &&& forall |k: int| 0 <= k < self.consumers@.len() && #[trigger] not_visited(visits, k) ==>
            prefix_at(self._prefixes@, k) == prefix_at(self._origin@.1, k)
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    open spec fn uses_predicate(callbacks: Self::Callbacks) -> bool {
        callbacks.1.is_some()
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        &&& (self._rights@.is_some() ==> self._extra@.is_none())
        &&& forall |i: int| 0 <= i < self.consumers@.len() ==> {
            let h = #[trigger] self.consumers@[i];
            &&& h.spsc_ready() || h.mp_ready()
            &&& (self._rights@.is_none() ==> if let Some(extra) = self._extra@ {
                extra.contains_key(i) && h.permits_shared(Some(extra[i]))
            } else { h.permits_shared(None) })
        }
        &&& callbacks_ready::<T, C, F>(self.consume, self.stop)
    }

    #[inline]
    fn take_partition(
        &mut self,
        partition: usize,
        limit: u64,
        has_next_partition: bool,
        Ghost(prior): Ghost<Visits<Self::Partition>>,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, T>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<Self::Callbacks>>,
    ) -> PartitionResult<Self::Partition> {
        hide(PartitionBatch::observed);
        hide(PartitionBatch::delivered);
        hide(PartitionBatch::tested);
        hide(drained_visits);
        let ghost k = partition as int;
        let ghost rights = self._rights@;
        proof {
            assert(!self._batches@.contains_key(k)) by {
                reveal(drained_visits);
            }
            assert(prefix_at(self._prefixes@, k) == prefix_at(self._origin@.1, k));
        }
        let tracked pass = if self._extra@.is_some() {
            Some(*self._extra.borrow().tracked_borrow().tracked_borrow(k))
        } else { None };
        let tracked token = if self._rights@.is_some() {
            Some(self._rights.borrow_mut().tracked_borrow_mut().tracked_remove(k))
        } else { None };
        let tracked prefix = if prefix_at(self._prefixes@, k).is_some() {
            Some(self._prefixes.borrow_mut().tracked_borrow_mut().tracked_remove(k))
        } else { None };
        let (count, event, Tracked(batch), Tracked(returned)) = drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
            has_next_partition,
            Tracked(self._view.borrow_mut()), Tracked(pass), Tracked(token), Tracked(prefix),
            Tracked(history),
            Tracked(callbacks),
        );
        proof {
            assert(self._rights@.is_some() == rights.is_some());
            if self._rights@.is_some() {
                assert(token == Some(rights.unwrap()[k]));
                assert(batch.items.len() == count) by {
                    reveal(PartitionBatch::observed);
                }
                assert(batch.reserved(&self.consumers@[k], token.unwrap(), returned.unwrap()));
                self._rights.borrow_mut().tracked_borrow_mut().tracked_insert(k, returned.tracked_unwrap());
            }
            assert(self._rights@.is_some() == rights.is_some());
            return_claim(self.consumers@, self._batches@, self._origin@.2,
                rights, self._rights@, k, batch);
            Multi::permits_shared_ownership();
            append_visit(prior, partition, event@);
            append_batch(
                self.consumers@, self.consumers@, self.consumers@, prior, self._batches@,
                self._origin@.0, self._origin@.1, partition, event@, batch,
            );
            self._batches.borrow_mut().tracked_insert(k, batch);
            let visits = prior.push((partition, event@));
            assert forall |i: int| 0 <= i < self.consumers@.len() && #[trigger] not_visited(visits, i)
                implies prefix_at(self._prefixes@, i) == prefix_at(self._origin@.1, i) by {
                assert(i != k && not_visited(prior, i));
                assert(prefix_at(self._prefixes@, i) == prefix_at(old(self)._prefixes@, i));
            }
            assert(self.recorded(visits));
            assert forall |i: int| 0 <= i < self.consumers@.len() implies {
                let h = #[trigger] self.consumers@[i];
                &&& h.spsc_ready() || h.mp_ready()
                &&& (self._rights@.is_none() ==> if let Some(extra) = self._extra@ {
                    extra.contains_key(i) && h.permits_shared(Some(extra[i]))
                } else { h.permits_shared(None) })
            } by {
                assert(self.consumers@[i] == old(self).consumers@[i]);
            }
            assert(self.ready());
        }
        (count, event)
    }
}

pub open spec fn predicate_mode<C, F>(
    states: Seq<((C, Option<F>), (C, Option<F>))>,
    present: bool,
) -> bool {
    forall|i: int| 0 <= i < states.len() ==> {
        let transition = #[trigger] states[i];
        transition.0.1.is_some() == present && transition.1.1.is_some() == present
    }
}

pub proof fn project_consumer<C, F>(
    states: Seq<((C, Option<F>), (C, Option<F>))>,
    consume: C,
    stop: Option<F>,
)
    requires callbacks_follow(states, (consume, stop)),
    ensures
        consume_handoffs(states).len() == states.len(),
        callbacks_follow(consume_handoffs(states), consume),
{
    let projected = consume_handoffs(states);
    if states.len() > 0 {
        assert(projected[0].0 == consume);
    }
    assert forall|i: int| 1 <= i < projected.len() implies
        (#[trigger] projected[i]).0 == projected[i - 1].1 by {
        assert(states[i].0 == states[i - 1].1);
    }
}

#[verifier::prophetic]
pub open spec fn callbacks_ready<T, C: FnMut(T), F: FnMut(&T) -> bool>(
    consume: C,
    stop: Option<F>,
) -> bool {
    &&& forall|value: T| #[trigger] call_requires(consume, (value,))
    &&& stop.is_some() ==> forall|value: &T| #[trigger] call_requires(stop.unwrap(), (value,))
}

#[inline]
pub(super) fn no_stop<T, F: FnMut(&T) -> bool>(_: F) -> (stop: Option<F>)
    ensures stop.is_none(),
{
    None
}

#[inline]
fn finish_borrow<T>(_value: &mut T)
    ensures *final(_value) == *old(_value),
{}

pub open spec fn current<T>(value: T) -> T {
    value
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    pub closed spec fn funded_drain(&self, credits: &Map<int, DrainCredits>, count: InstanceId) -> bool {
        funded(self.live_consumers(), *credits, count)
    }

    pub proof fn bind_drain(&self, credits: &Map<int, DrainCredits>, count: InstanceId)
        requires forall |i: int| 0 <= i < self.live_consumers().len() ==> {
            &&& #[trigger] credits.contains_key(i)
            &&& credits[i].matches_reader(&self.live_consumers()[i], count)
        },
        ensures self.funded_drain(credits, count),
    {}

    pub open spec fn submitted_prefixes(prefixes: Option<&Map<int, MpPublications<T>>>) -> Prefixes<T> {
        borrowed_prefixes(prefixes)
    }

    #[inline]
    #[allow(clippy::too_many_arguments, reason = "the drain view, publication prefixes and checkout rights are erased")]
    fn drain_selected<C, F>(
        &mut self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        start_partition: usize,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefixes): Tracked<Option<&Map<int, MpPublications<T>>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> (result: DrainOutcome<T, S, Consumer<T, Single, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            old(self).checked_out(),
            old(self).consumer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            old(self).drained_scan(final(self), result.1@.visits(), result.2@, old(view)@, final(view)@, borrowed_prefixes(prefixes)),
            batch_callbacks(result.2@, consume, stop),
            final(self).checked_out(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                old(self).consumer_partitions().len() as usize,
                start_partition % old(self).consumer_partitions().len() as usize,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), old(self).consumer_partitions()),
            result.1@.visits().len() == old(self).consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        hide(PartitionBatch::observed);
        hide(PartitionBatch::delivered);
        hide(PartitionBatch::tested);
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        let ghost orig_view = self._views.1@@;
        let ghost initial = self._initial@;
        proof { ThreadView::contains_refl(orig_view); }
        let partitions = self.consumers.len();
        let tracked init_view = self._views.1.borrow().join(*view);
        let ghost prior = self.consumers@;
        proof {
            ThreadView::contains_refl(init_view@);
            assert forall |i: int| 0 <= i < prior.len() implies {
                let handle = #[trigger] prior[i];
                &&& (handle.mp_attached_at(init_view@) || handle.spsc_attached_at(init_view@))
            } by {
                if prior[i].spsc_attached_at(orig_view) {
                    prior[i].spsc_attached_later(orig_view, init_view@);
                } else {
                    prior[i].mp_attached_later(orig_view, init_view@);
                }
            }
        }
        let mut drain = SingleDrainContext {
            guard: (),
            _payments: Tracked(Payments { value: None }),
            consumers: &mut self.consumers,
            view: Tracked(init_view),
            initial: Ghost(initial),
            orig_view: Ghost(init_view@),
            _prior: Ghost(prior),
            _prefixes: Tracked(prefixes),
            _batches: Tracked(Map::tracked_empty()),
            consume,
            stop,
        };
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions(
            &mut drain, partitions, start_partition, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        let SingleDrainContext { consumers: _consumers, view: returned_view, _batches: batches, .. } = drain;
        finish_borrow(_consumers);
        self._views.1 = returned_view;
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            ThreadView::contains_trans(after_view, init_view@, orig_view);
            ThreadView::contains_trans(after_view, init_view@, view@);
            *view = *returned_view.borrow();
            assert forall|i: int|
                #![trigger self.consumer_partitions()[i]]
                #![trigger self.acquired_views().dom().contains(i)]
                0 <= i < self.consumer_partitions().len() implies
                self.acquired_views().dom().contains(i)
                    && self.checkout_view().contains(self.acquired_views()[i]@)
                    && (Single::MULTI ==> self.consumer_partitions()[i].shared_handle())
                    && (!Single::MULTI ==> self.consumer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                assert(old(self).consumer_partitions()[i] == self.consumer_partitions()[i]);
                ThreadView::contains_trans(after_view, orig_view, self.acquired_views()[i]@);
            };
        }
        (total, Tracked(receipt), batches)
    }

    #[inline]
    fn drain_selected_from_zero<C, F>(
        &mut self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefixes): Tracked<Option<&Map<int, MpPublications<T>>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> (result: DrainOutcome<T, S, Consumer<T, Single, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            old(self).checked_out(),
            old(self).consumer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            old(self).drained_scan(final(self), result.1@.visits(), result.2@, old(view)@, final(view)@, borrowed_prefixes(prefixes)),
            batch_callbacks(result.2@, consume, stop),
            final(self).checked_out(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                old(self).consumer_partitions().len() as usize,
                0,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), old(self).consumer_partitions()),
            result.1@.visits().len() == old(self).consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        self.drain_with_guard_from_zero((), Tracked(&mut Payments { value: None }),
            consume, stop, limit, Tracked(view), Tracked(prefixes), Tracked(history))
    }

    #[inline]
    #[allow(clippy::too_many_arguments, reason = "erased payment and visit witnesses accompany the callback arguments")]
    fn drain_with_guard_from_zero<C, F, D: DrainGuard>(
        &mut self,
        guard: D,
        Tracked(payments): Tracked<&mut Payments>,
        consume: C,
        stop: Option<F>,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefixes): Tracked<Option<&Map<int, MpPublications<T>>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> (result: DrainOutcome<T, S, Consumer<T, Single, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            holds(&guard, old(self).live_consumers(), *old(payments)),
            old(self).checked_out(),
            old(self).consumer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            holds(&guard, final(self).live_consumers(), *final(payments)),
            old(payments).value.is_some() ==> final(payments).value.unwrap().0@.0 == old(payments).value.unwrap().0@.0 + result.0,
            old(self).drained_scan(final(self), result.1@.visits(), result.2@, old(view)@, final(view)@, borrowed_prefixes(prefixes)),
            batch_callbacks(result.2@, consume, stop),
            final(self).checked_out(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                old(self).consumer_partitions().len() as usize,
                0,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), old(self).consumer_partitions()),
            result.1@.visits().len() == old(self).consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        hide(PartitionBatch::observed);
        hide(PartitionBatch::delivered);
        hide(PartitionBatch::tested);
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        let ghost orig_view = self._views.1@@;
        let ghost initial = self._initial@;
        proof { ThreadView::contains_refl(orig_view); }
        let partitions = self.consumers.len();
        let tracked init_view = self._views.1.borrow().join(*view);
        let ghost prior = self.consumers@;
        proof {
            ThreadView::contains_refl(init_view@);
            assert forall |i: int| 0 <= i < prior.len() implies {
                let handle = #[trigger] prior[i];
                &&& (handle.mp_attached_at(init_view@) || handle.spsc_attached_at(init_view@))
            } by {
                if prior[i].spsc_attached_at(orig_view) {
                    prior[i].spsc_attached_later(orig_view, init_view@);
                } else {
                    prior[i].mp_attached_later(orig_view, init_view@);
                }
            }
        }
        let tracked initial_payments = if payments.value.is_some() { Some(payments.value.tracked_take()) } else { None };
        let mut drain = SingleDrainContext {
            guard,
            _payments: Tracked(Payments { value: initial_payments }),
            consumers: &mut self.consumers,
            view: Tracked(init_view),
            initial: Ghost(initial),
            orig_view: Ghost(init_view@),
            _prior: Ghost(prior),
            _prefixes: Tracked(prefixes),
            _batches: Tracked(Map::tracked_empty()),
            consume,
            stop,
        };
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions_from_zero(
            &mut drain, partitions, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        let SingleDrainContext { consumers: _consumers, view: returned_view, _batches: batches, _payments: mut _returned, .. } = drain;
        proof { tracked_swap(payments, _returned.borrow_mut()); }
        finish_borrow(_consumers);
        self._views.1 = returned_view;
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            ThreadView::contains_trans(after_view, init_view@, orig_view);
            ThreadView::contains_trans(after_view, init_view@, view@);
            *view = *returned_view.borrow();
            assert forall|i: int|
                #![trigger self.consumer_partitions()[i]]
                #![trigger self.acquired_views().dom().contains(i)]
                0 <= i < self.consumer_partitions().len() implies
                self.acquired_views().dom().contains(i)
                    && self.checkout_view().contains(self.acquired_views()[i]@)
                    && (Single::MULTI ==> self.consumer_partitions()[i].shared_handle())
                    && (!Single::MULTI ==> self.consumer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                assert(old(self).consumer_partitions()[i] == self.consumer_partitions()[i]);
                ThreadView::contains_trans(after_view, orig_view, self.acquired_views()[i]@);
            };
        }
        (total, Tracked(receipt), batches)
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    pub open spec fn submitted_prefixes(prefixes: Prefixes<T>) -> Prefixes<T> {
        prefixes
    }

    #[inline]
    #[allow(clippy::too_many_arguments, reason = "the drain view, publication prefixes and checkout rights are erased")]
    fn drain_selected<C, F>(
        &self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        start_partition: usize,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefixes): Tracked<Prefixes<T>>,
        Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
        Tracked(idle): Tracked<Option<Map<int, McIdle>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> (result: ReservedOutcome<T, S, Consumer<T, Multi, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            self.poll_access(idle, extra),
            self.consumer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            self.drained_scan(self, result.1@.visits(), result.2@, old(view)@, final(view)@, prefixes),
            batch_callbacks(result.2@, consume, stop),
            self.poll_access(result.3@, extra),
            returned_claims(self.consumer_partitions(), result.2@, idle, result.3@),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                self.consumer_partitions().len() as usize,
                start_partition % self.consumer_partitions().len() as usize,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), self.consumer_partitions()),
            result.1@.visits().len() == self.consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        hide(PartitionBatch::observed);
        hide(PartitionBatch::delivered);
        hide(PartitionBatch::tested);
        // The traversal already proves these facts for the complete visit sequence.
        hide(drain_visits);
        hide(visits_select);
        hide(drain_effects);
        hide(PartitionBatch::reserved);
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
            ThreadView::contains_refl(view@);
            assert(self.consumers@ =~= self.consumer_partitions());
        }
        let consumers = self.consumers.as_slice();
        let partitions = consumers.len();
        let mut drain = MultiDrainContext {
            consumers,
            _origin: Ghost((view@, prefixes, idle)),
            _prefixes: Tracked(prefixes),
            _batches: Tracked(Map::tracked_empty()),
            _view: Tracked(*view),
            _extra: Tracked(extra),
            _rights: Tracked(idle),
            consume,
            stop,
        };
        proof {
            assert(drain.consumers@ == self.consumer_partitions());
            assert forall |j: int| 0 <= j < drain.consumers@.len() implies {
                let h = #[trigger] drain.consumers@[j];
                &&& h.spsc_ready() || h.mp_ready()
                &&& (idle.is_none() ==> if let Some(passes) = extra {
                    passes.contains_key(j) && h.permits_shared(Some(passes[j]))
                } else { h.permits_shared(None) })
            } by {
                assert(drain.consumers@[j] == self.consumer_partitions()[j]);
            }
            assert(limit == 0 || drain.ready());
        }
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions(
            &mut drain, partitions, start_partition, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        proof { *view = *drain._view.borrow(); }
        (total, Tracked(receipt), drain._batches, drain._rights)
    }

    #[inline]
    #[allow(clippy::too_many_arguments, reason = "the drain view, publication prefixes and checkout rights are erased")]
    fn drain_selected_from_zero<C, F>(
        &self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefixes): Tracked<Prefixes<T>>,
        Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
        Tracked(idle): Tracked<Option<Map<int, McIdle>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> (result: ReservedOutcome<T, S, Consumer<T, Multi, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            self.poll_access(idle, extra),
            self.consumer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            self.drained_scan(self, result.1@.visits(), result.2@, old(view)@, final(view)@, prefixes),
            batch_callbacks(result.2@, consume, stop),
            self.poll_access(result.3@, extra),
            returned_claims(self.consumer_partitions(), result.2@, idle, result.3@),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                self.consumer_partitions().len() as usize,
                0,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), self.consumer_partitions()),
            result.1@.visits().len() == self.consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        hide(PartitionBatch::observed);
        hide(PartitionBatch::delivered);
        hide(PartitionBatch::tested);
        // The traversal already proves these facts for the complete visit sequence.
        hide(drain_visits);
        hide(visits_select);
        hide(drain_effects);
        hide(PartitionBatch::reserved);
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
            ThreadView::contains_refl(view@);
            assert(self.consumers@ =~= self.consumer_partitions());
        }
        let consumers = self.consumers.as_slice();
        let partitions = consumers.len();
        let mut drain = MultiDrainContext {
            consumers,
            _origin: Ghost((view@, prefixes, idle)),
            _prefixes: Tracked(prefixes),
            _batches: Tracked(Map::tracked_empty()),
            _view: Tracked(*view),
            _extra: Tracked(extra),
            _rights: Tracked(idle),
            consume,
            stop,
        };
        proof {
            assert(drain.consumers@ == self.consumer_partitions());
            assert forall |j: int| 0 <= j < drain.consumers@.len() implies {
                let h = #[trigger] drain.consumers@[j];
                &&& h.spsc_ready() || h.mp_ready()
                &&& (idle.is_none() ==> if let Some(passes) = extra {
                    passes.contains_key(j) && h.permits_shared(Some(passes[j]))
                } else { h.permits_shared(None) })
            } by {
                assert(drain.consumers@[j] == self.consumer_partitions()[j]);
            }
            assert(limit == 0 || drain.ready());
        }
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions_from_zero(
            &mut drain, partitions, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        proof { *view = *drain._view.borrow(); }
        (total, Tracked(receipt), drain._batches, drain._rights)
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    /// Drains like [`Self::drain_while`] and adds one held entry before each callback.
    /// Supply the guard for the count used to publish every item in these partitions.
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
            Tracked(prefixes): Tracked<Option<&Map<int, MpPublications<T>>>>,
            Tracked(handle): Tracked<LeavingHandle>,
            Tracked(credits): Tracked<&mut Map<int, DrainCredits>>
        -> out: (Tracked<PartitionReceipt<Consumer<T, Single, S>, (C, Option<F>)>>, Tracked<Batches<T, S>>, Tracked<LeavingHandle>)
        requires
            old(self).checked_out(), old(self).consumer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, Some(stop)),
            guard.wf(), handle.id() == guard.handle_id(),
            old(self).funded_drain(old(credits), guard.id()),
        ensures
            final(self).checked_out(),
            out.2@.id() == handle.id(), out.2@@.0 == handle@.0 + count,
            final(self).funded_drain(final(credits), guard.id()),
            old(self).drained_scan(final(self), out.0@.visits(), out.1@, old(view)@, final(view)@, Self::submitted_prefixes(prefixes)),
            batch_callbacks(out.1@, consume, Some(stop)),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(out.0@.visits()),
            drain_visits(out.0@.visits(), old(self).consumer_partitions().len() as usize, 0, limit, count),
            visits_select(out.0@.visits(), old(self).consumer_partitions()),
            out.0@.visits().len() == old(self).consumer_partitions().len() || count == limit,
            out.0@.handoffs().len() == out.0@.visits().len(),
            out.0@.initial() == (consume, Some(stop)),
            callbacks_follow(out.0@.handoffs(), (consume, Some(stop))),
            predicate_mode(out.0@.handoffs(), true),
        opens_invariants any
    )]
    #[inline]
    pub fn drain_counted<C, F>(
        &mut self,
        guard: &Leaving<'_>,
        consume: C,
        stop: F,
        limit: u64,
    ) -> u64
    where
        C: FnMut(T),
        F: FnMut(&T) -> bool,
    {
        proof_decl! {
            let tracked mut readers = Map::tracked_empty();
            tracked_swap(credits, &mut readers);
            let tracked mut payments = Payments { value: Some((handle, readers)) };
        }
        let (count, _trace, _batches) = verus_exec_expr! {
            self.drain_with_guard_from_zero(guard, Tracked(&mut payments), consume, Some(stop), limit,
                Tracked(view), Tracked(prefixes), Tracked(history))
        };
        proof_decl! {
            let tracked (updated, readers) = payments.value.tracked_unwrap();
            *credits = readers;
        }
        proof_with! { |= (_trace, _batches, Tracked(updated)) }
        count
    }
}

macro_rules! partition_drains {
    ($role:ty, $recv:ty, $initial:ident, $after:ident, $access:ident, $prefix:ty
        $(, $idle:ident : $right:ty, $extra:ident, $next:ident)?) => {
        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Like [`Self::drain`], also stopping each partition's visit before its first matching item.
            #[verus_spec(count =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(prefixes): Tracked<$prefix>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Tracked<PartitionReceipt<Consumer<T, $role, S>, (C, Option<F>)>>, Tracked<Batches<T, S>> $(, Tracked<$right>)?)
                requires
                    $initial(self).$access($($idle, $extra)?),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || callbacks_ready::<T, C, F>(consume, Some(stop)),
                ensures
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $initial(self).drained_scan($after(self), out.0@.visits(), out.1@, old(view)@, final(view)@, Self::submitted_prefixes(prefixes)),
                    $($initial(self).poll_access(out.2@, $extra),
                      returned_claims($initial(self).consumer_partitions(), out.1@, $idle, out.2@),)?
                    batch_callbacks(out.1@, consume, Some(stop)),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(out.0@.visits()),
                    drain_visits(out.0@.visits(), $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(out.0@.visits(), $initial(self).consumer_partitions()),
                    out.0@.visits().len() == $initial(self).consumer_partitions().len() || count == limit,
                    out.0@.handoffs().len() == out.0@.visits().len(),
                    out.0@.initial() == (consume, Some(stop)),
                    callbacks_follow(out.0@.handoffs(), (consume, Some(stop))),
                    predicate_mode(out.0@.handoffs(), true),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_while<C, F>(self: $recv, consume: C, stop: F, limit: u64) -> u64
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (count, _trace, _batches $(, $next)?) = verus_exec_expr!(self.drain_selected_from_zero(consume, Some(stop), limit, Tracked(view), Tracked(prefixes),
                    $(Tracked($extra), Tracked($idle),)? Tracked(history)));
                proof_with! { |= (_trace, _batches $(, $next)?) }
                count
            }

            /// Hands up to `limit` elements to `consume`, partition by partition, and returns how many.
            /// Each visit drains only the available FIFO prefix. A short visit leaves budget for
            /// later partitions.
            #[verus_spec(count =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(prefixes): Tracked<$prefix>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Tracked<PartitionReceipt<Consumer<T, $role, S>, C>>, Tracked<Batches<T, S>> $(, Tracked<$right>)?)
                requires
                    $initial(self).$access($($idle, $extra)?),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $initial(self).drained_scan($after(self), out.0@.visits(), out.1@, old(view)@, final(view)@, Self::submitted_prefixes(prefixes)),
                    $($initial(self).poll_access(out.2@, $extra),
                      returned_claims($initial(self).consumer_partitions(), out.1@, $idle, out.2@),)?
                    all_delivered(out.1@, consume),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(out.0@.visits()),
                    drain_visits(out.0@.visits(), $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(out.0@.visits(), $initial(self).consumer_partitions()),
                    out.0@.visits().len() == $initial(self).consumer_partitions().len() || count == limit,
                    out.0@.handoffs().len() == out.0@.visits().len(),
                    out.0@.initial() == consume,
                    callbacks_follow(out.0@.handoffs(), consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain<C: FnMut(T)>(self: $recv, consume: C, limit: u64) -> u64 {
                let (count, _trace, _batches $(, $next)?) = verus_exec_expr!(self.drain_selected_from_zero(consume, no_stop(|_: &T| false), limit, Tracked(view), Tracked(prefixes),
                    $(Tracked($extra), Tracked($idle),)? Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.handoffs(), false));
                    project_consumer(_trace@.handoffs(), consume, None);
                }
                proof_decl! { let tracked reported = _trace.get().into_consumer(); }
                proof_with! { |= (Tracked(reported), _batches $(, $next)?) }
                count
            }

            /// [`drain`](Self::drain) without a limit.
            #[verus_spec(count =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(prefixes): Tracked<$prefix>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Tracked<PartitionReceipt<Consumer<T, $role, S>, C>>, Tracked<Batches<T, S>> $(, Tracked<$right>)?)
                requires
                    $initial(self).$access($($idle, $extra)?),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    forall|value: T| #[trigger] call_requires(consume, (value,)),
                ensures
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $initial(self).drained_scan($after(self), out.0@.visits(), out.1@, old(view)@, final(view)@, Self::submitted_prefixes(prefixes)),
                    $($initial(self).poll_access(out.2@, $extra),
                      returned_claims($initial(self).consumer_partitions(), out.1@, $idle, out.2@),)?
                    all_delivered(out.1@, consume),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(out.0@.visits()),
                    drain_visits(out.0@.visits(), $initial(self).consumer_partitions().len() as usize, 0, u64::MAX, count),
                    visits_select(out.0@.visits(), $initial(self).consumer_partitions()),
                    out.0@.visits().len() == $initial(self).consumer_partitions().len() || count == u64::MAX,
                    out.0@.handoffs().len() == out.0@.visits().len(),
                    out.0@.initial() == consume,
                    callbacks_follow(out.0@.handoffs(), consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_all<C: FnMut(T)>(self: $recv, consume: C) -> u64 {
                let (count, _trace, _batches $(, $next)?) = verus_exec_expr!(self.drain_selected_from_zero(consume, no_stop(|_: &T| false), u64::MAX, Tracked(view), Tracked(prefixes),
                    $(Tracked($extra), Tracked($idle),)? Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.handoffs(), false));
                    project_consumer(_trace@.handoffs(), consume, None);
                }
                proof_decl! { let tracked reported = _trace.get().into_consumer(); }
                proof_with! { |= (Tracked(reported), _batches $(, $next)?) }
                count
            }

            /// Like [`Self::drain`], but starts at the wrapped index and visits each partition at most once.
            #[verus_spec(count =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(prefixes): Tracked<$prefix>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Tracked<PartitionReceipt<Consumer<T, $role, S>, C>>, Tracked<Batches<T, S>> $(, Tracked<$right>)?)
                requires
                    $initial(self).$access($($idle, $extra)?),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $initial(self).drained_scan($after(self), out.0@.visits(), out.1@, old(view)@, final(view)@, Self::submitted_prefixes(prefixes)),
                    $($initial(self).poll_access(out.2@, $extra),
                      returned_claims($initial(self).consumer_partitions(), out.1@, $idle, out.2@),)?
                    all_delivered(out.1@, consume),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(out.0@.visits()),
                    drain_visits(out.0@.visits(), $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, count),
                    visits_select(out.0@.visits(), $initial(self).consumer_partitions()),
                    out.0@.visits().len() == $initial(self).consumer_partitions().len() || count == limit,
                    out.0@.handoffs().len() == out.0@.visits().len(),
                    out.0@.initial() == consume,
                    callbacks_follow(out.0@.handoffs(), consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_from<C>(self: $recv, consume: C, limit: u64, start_partition: usize) -> u64
            where C: FnMut(T),
            {
                let (count, _trace, _batches $(, $next)?) = verus_exec_expr!(self.drain_selected(consume, no_stop(|_: &T| false), limit, start_partition, Tracked(view), Tracked(prefixes),
                    $(Tracked($extra), Tracked($idle),)? Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.handoffs(), false));
                    project_consumer(_trace@.handoffs(), consume, None);
                }
                proof_decl! { let tracked reported = _trace.get().into_consumer(); }
                proof_with! { |= (Tracked(reported), _batches $(, $next)?) }
                count
            }
        }
    };
}

partition_drains!(
    Single,
    &mut Self,
    old,
    final,
    checked_out,
    Option<&Map<int, MpPublications<T>>>
);
partition_drains!(Multi, &Self, current, current, poll_access, Prefixes<T>, idle: Option<Map<int, McIdle>>, extra, _next);
