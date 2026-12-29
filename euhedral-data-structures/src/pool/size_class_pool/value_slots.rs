// verus: proven
//! Preallocated value storage and its slot admission and handoff.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::available_slots::AvailableSlots;
#[cfg(verus_keep_ghost)]
pub(super) use super::available_slots::values::PublishedValue;
#[cfg(verus_keep_ghost)]
use super::available_slots::values::{
    SlotCustody, ValueOwner, initial_slots, locations, pending_actors, pending_links,
};
#[cfg(verus_keep_ghost)]
pub(super) use super::available_slots::{
    CreditCall, CreditIssuer, CreditReceipt, CreditRequest, LinkDirectory, LinkOwner,
    PushAdmission, SlotActors, SlotCheckout, SlotLease, SlotReturn,
};
use crate::pool::banked_lifo::StorageError;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::{
    ActorPhase, SlotActorCatalog, SlotActorPermits, owns_write,
};

verus! {

broadcast use euhedral_weak_memory::atomic_weak::group_view_history;

pub(super) struct ValueSlots {
    admission: AvailableSlots,
    values: Vec<PAtomicWeakU64>,
}

impl ValueSlots {
    pub(super) proof fn log(tracked &self) -> (tracked log: &AvailableSlots)
        ensures log.identity() == self.identity(),
    {
        &self.admission
    }

    pub(super) proof fn admission_counts(
        tracked &self, bitmap_ns: int, tracked issuer: &CreditIssuer, tracked event: &CreditReceipt,
    ) -> (counts: (nat, nat, nat, nat))
        requires
            self.well_formed(bitmap_ns),
            issuer.instance_id() == self.identity(), event.instance_id() == self.identity(),
            event.element().2.returned_slot.is_none(),
        ensures ({
            let (first, credits, admissions, edits) = counts;
            &&& first < event.element().1 <= first + credits
            &&& 1 <= admissions <= issuer.value()
            &&& credits <= issuer.value()
            &&& credits <= 2 * admissions
            &&& edits <= 2 * admissions
        }),
    {
        self.admission.admission_counts(issuer, event)
    }

    pub(super) proof fn refusal_bound(tracked &self, bitmap_ns: int, tracked issuer: &CreditIssuer, tracked event: &CreditReceipt)
        requires self.well_formed(bitmap_ns), issuer.instance_id() == self.identity(), event.instance_id() == self.identity(),
            event.element().2.full(),
        ensures self.capacity() < issuer.value(),
    {
        self.admission.refusal_bound(issuer, event);
    }

    pub(super) proof fn unspent_refusal_bound(
        tracked &self,
        bitmap_ns: int,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            self.well_formed(bitmap_ns),
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            event.element().2.full(),
        ensures self.capacity() + 1 < issuer.value(),
    {
        self.admission.unspent_refusal_bound(issuer, event, unspent);
    }

    pub(super) proof fn return_recorded(
        tracked &self,
        bitmap_ns: int,
        tracked returned: &CreditReceipt,
        tracked event: &CreditReceipt,
    )
        requires
            self.well_formed(bitmap_ns),
            returned.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            returned.element().2.returned_slot.is_some(),
            returned.element().1 < event.element().1,
        ensures
            event.element().2.completed_returns.contains(returned.element().1),
    {
        self.admission.return_recorded(returned, event);
    }

    pub(super) proof fn distinct_return_timestamps(
        tracked &self,
        bitmap_ns: int,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
    )
        requires
            self.well_formed(bitmap_ns),
            first.instance_id() == self.identity(),
            second.instance_id() == self.identity(),
            first.element().0 != second.element().0,
        ensures
            first.element().1 != second.element().1,
    {
        self.admission.distinct_return_timestamps(first, second);
    }

    pub(super) proof fn recycled_refusal_bound(
        tracked &self,
        bitmap_ns: int,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        stamps: Set<nat>,
    )
        requires
            self.well_formed(bitmap_ns),
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.capacity() + 2 * event.element().2.completed_returns.len() < issuer.value(),
            self.capacity() + 2 * stamps.len() < issuer.value(),
    {
        self.admission.recycled_refusal_bound(issuer, event, stamps);
    }

    pub(super) proof fn unspent_recycled_refusal_bound(
        tracked &self,
        bitmap_ns: int,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
        stamps: Set<nat>,
    )
        requires
            self.well_formed(bitmap_ns),
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.capacity() + 2 * event.element().2.completed_returns.len() + 1 < issuer.value(),
            self.capacity() + 2 * stamps.len() + 1 < issuer.value(),
    {
        self.admission.unspent_recycled_refusal_bound(issuer, event, unspent, stamps);
    }

    pub(super) proof fn distinct_grants(
        tracked &self, bitmap_ns: int, tracked issuer: &CreditIssuer, tracked first: &CreditReceipt, tracked second: &CreditReceipt,
    )
        requires
            self.well_formed(bitmap_ns), issuer.instance_id() == self.identity(),
            first.instance_id() == self.identity(), second.instance_id() == self.identity(),
            first.element().2.granted(), second.element().2.granted(), first.element().0 != second.element().0,
        ensures 4 <= self.capacity() + issuer.value(),
    {
        self.admission.distinct_grants(issuer, first, second);
    }

    pub(super) proof fn unspent_distinct_grants(
        tracked &self,
        bitmap_ns: int,
        tracked issuer: &CreditIssuer,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            self.well_formed(bitmap_ns),
            issuer.instance_id() == self.identity(),
            first.instance_id() == self.identity(),
            second.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            first.element().2.granted(),
            second.element().2.granted(),
            first.element().0 != second.element().0,
        ensures 5 <= self.capacity() + issuer.value(),
    {
        self.admission.unspent_distinct_grants(issuer, first, second, unspent);
    }

    pub(super) closed spec fn capacity(&self) -> nat {
        self.values@.len()
    }

    pub(super) closed spec fn well_formed(&self, bitmap_ns: int) -> bool {
        &&& self.admission.wf(bitmap_ns)
        &&& self.admission.slots() == self.capacity()
        &&& self.admission.value_locations() == locations(self.values@)
    }

    pub(super) closed spec fn owns(&self, idx: u32, lease: SlotLease) -> bool {
        &&& idx < self.capacity()
        &&& lease.instance_id() == self.admission.identity()
        &&& lease.element() == idx
        &&& lease.value_owner().valid(self.values@[idx as int].loc())
        &&& lease.valid_publication()
    }

    pub(super) proof fn distinct_slots(
        &self, left: u32, right: u32, tracked first: &mut SlotLease, tracked second: &SlotLease,
    )
        requires self.owns(left, *old(first)), self.owns(right, *second),
        ensures left != right, *final(first) == *old(first),
    {
        first.word.point.disjoint(&second.word.point);
    }

    pub(super) proof fn distinct_published(
        &self, left: u32, right: u32, tracked first: &mut PublishedValue, tracked second: &PublishedValue,
    )
        requires self.published(left, *old(first)), self.published(right, *second),
        ensures left != right, *final(first) == *old(first),
    {
        self.distinct_slots(left, right, &mut first.lease, &second.lease);
    }

    pub(super) closed spec fn link_directory(&self) -> LinkDirectory {
        self.admission.link_directory()
    }

    pub(super) closed spec fn slot_actor_id(&self) -> vstd::tokens::InstanceId {
        self.admission.slot_actor_id()
    }

    pub(super) open spec fn owns_link(&self, idx: u32, link: LinkOwner, view: ThreadView) -> bool {
        owns_write(self.link_directory(), idx as nat, link, view) && link.payload.is_none()
    }

    pub(super) closed spec fn value_locations(&self) -> Seq<CellId> {
        self.admission.value_locations()
    }

    pub(super) open spec fn published_at(
        slots_id: InstanceId, value_locs: Seq<CellId>, idx: u32, value: PublishedValue,
    ) -> bool {
        &&& (idx as nat) < value_locs.len()
        &&& value.lease.instance_id() == slots_id
        &&& value.lease.element() == idx
        &&& value.lease.value_owner().valid(value_locs[idx as int])
        &&& value.lease.valid_publication()
        &&& value.lease.value_owner().seen(value.view)
        &&& value.view.contains(value.lease.released_view())
    }

    pub(super) proof fn published_to_at(&self, bitmap_ns: int, idx: u32, value: PublishedValue)
        requires self.well_formed(bitmap_ns), self.published(idx, value),
        ensures Self::published_at(self.identity(), self.value_locations(), idx, value),
    {}

    pub(super) proof fn published_from_at(&self, bitmap_ns: int, idx: u32, value: PublishedValue)
        requires self.well_formed(bitmap_ns), Self::published_at(self.identity(), self.value_locations(), idx, value),
        ensures self.published(idx, value),
    {}

    pub(super) proof fn project_value_locations_len(&self, bitmap_ns: int)
        requires self.well_formed(bitmap_ns),
        ensures self.value_locations().len() == self.capacity(),
    {}

    pub(super) open spec fn acquired(&self, idx: u32, checkout: SlotCheckout, view: ThreadView) -> bool {
        &&& self.owns(idx, checkout.lease)
        &&& checkout.lease.value_owner().seen(view)
        &&& view.contains(checkout.lease.released_view())
        &&& self.owns_link(idx, checkout.link, view)
        &&& checkout.actors.matches(self.slot_actor_id(), ActorPhase::Outside(idx))
    }

    pub(super) open spec fn checked_out(&self, idx: u32, checkout: SlotCheckout, view: ThreadView) -> bool {
        &&& self.owns(idx, checkout.lease)
        &&& checkout.lease.value_owner().seen(view)
        &&& view.contains(checkout.lease.released_view())
        &&& self.owns_link(idx, checkout.link, view)
        &&& checkout.actors.matches(self.slot_actor_id(), ActorPhase::Reserved(idx))
    }

    pub(super) closed spec fn published(&self, idx: u32, value: PublishedValue) -> bool {
        &&& self.owns(idx, value.lease)
        &&& value.lease.value_owner().seen(value.view)
        &&& value.view.contains(value.lease.released_view())
    }

    pub(super) closed spec fn identity(&self) -> vstd::tokens::InstanceId {
        self.admission.identity()
    }

    pub(super) closed spec fn credit_ns(&self) -> int {
        self.admission.credit_ns()
    }

    pub(super) closed spec fn credit_seen(&self, view: ThreadView, at: nat) -> bool {
        self.admission.credit_seen(view, at)
    }

    pub(super) proof fn carry_credit_seen(&self, earlier: ThreadView, later: ThreadView, at: nat)
        requires
            self.credit_seen(earlier, at),
            later.contains(earlier),
        ensures
            self.credit_seen(later, at),
    {
        self.admission.carry_credit_seen(earlier, later, at);
    }

    /// An owned slot lease belongs to an index inside the storage.
    pub(super) proof fn owns_in_range(&self, idx: u32, lease: SlotLease)
        requires self.owns(idx, lease),
        ensures idx < self.capacity(),
    {}

    /// A published value belongs to an index inside the storage.
    pub(super) proof fn published_in_range(&self, idx: u32, value: PublishedValue)
        requires self.published(idx, value),
        ensures idx < self.capacity(),
    {}

    /// Gives the return path the exact lease after acquiring a published value.
    pub(super) proof fn lease_for_return(
        &self, idx: u32, tracked value: PublishedValue, view: ThreadView,
    ) -> (tracked lease: SlotLease)
        requires self.published(idx, value), view.contains(value.view),
        ensures
            lease == value.lease,
            self.owns(idx, lease),
            lease.value_owner().seen(view),
            view.contains(lease.released_view()),
    {
        value.lease.value_owner().seen_after(value.view, view);
        ThreadView::contains_trans(view, value.view, value.lease.released_view());
        value.lease
    }

    /// Relates a newly acquired lease to an earlier return of the same slot.
    pub(super) proof fn acquire_covers_return(
        tracked &self,
        idx: u32,
        tracked lease: &SlotLease,
        tracked returned: &SlotReturn,
        bitmap_ns: int,
    )
        requires
            self.well_formed(bitmap_ns),
            self.owns(idx, *lease),
            returned.publication.instance_id() == self.identity(),
            returned.publication.element().0 == idx,
        ensures
            lease.released_at() >= returned.publication.element().1.0,
            lease.released_view().contains(returned.publication.element().1.1),
    {
        self.admission.acquire_covers_return(lease, &returned.publication, bitmap_ns);
    }

    pub(super) proof fn issue(
        tracked &self, tracked issuer: &mut CreditIssuer, request: CreditRequest, bitmap_ns: int,
    ) -> (tracked call: CreditCall)
        requires self.well_formed(bitmap_ns), old(issuer).instance_id() == self.identity(),
        ensures final(issuer).instance_id() == self.identity(),
            final(issuer).value() == old(issuer).value() + 1,
            call.instance_id() == self.identity(), call.key() == old(issuer).value(),
            call.value() == request,
    {
        self.admission.issue(issuer, request, bitmap_ns)
    }
}

} // verus!

#[verus_verify]
impl ValueSlots {
    #[verus_spec(result =>
        with Ghost(credit_ns): Ghost<int>, Ghost(bitmap_ns): Ghost<int>,
            Ghost(directory): Ghost<LinkDirectory>, Tracked(startup): Tracked<(Map<nat, LinkOwner>, ViewSeen)>,
            Tracked(catalog): Tracked<&SlotActorCatalog>, Tracked(permits): Tracked<SlotActorPermits>
            -> initialized: Tracked<(ViewSeen, Option<CreditIssuer>)>
        requires capacity > 0, catalog.capacity() == capacity,
            pending_links(directory, startup.0, 0, capacity as nat, startup.1@),
            pending_actors(permits, catalog.id(), 0, capacity as nat),
        ensures
            result.is_ok() == initialized@.1.is_some(),
            initialized@.0@.contains(startup.1@),
            result.is_err() ==> initialized@.0 == startup.1,
            result.is_ok() ==> {
                let slots = result->Ok_0;
                &&& slots.well_formed(bitmap_ns)
                &&& slots.capacity() == capacity
                &&& slots.value_locations().len() == capacity
                &&& slots.link_directory() == directory
                &&& slots.slot_actor_id() == catalog.id()
                &&& slots.credit_ns() == credit_ns
                &&& initialized@.1.unwrap().instance_id() == slots.identity()
                &&& initialized@.1.unwrap().value() == 0
            },
    )]
    pub(super) fn allocate(capacity: u32) -> Result<Self, StorageError> {
        let reserved = AvailableSlots::reserve_words(capacity);
        if reserved.is_err() {
            return {
                proof_decl! {
                    ThreadView::contains_refl(startup.1@);
                    let tracked refused = (startup.1, None::<CreditIssuer>);
                }
                proof_with! { |= Tracked(refused) }
                Err(StorageError)
            };
        }
        let words = reserved.unwrap();
        let mut values = Vec::new();
        if values.try_reserve_exact(capacity as usize).is_err() {
            return {
                proof_decl! {
                    ThreadView::contains_refl(startup.1@);
                    let tracked refused = (startup.1, None::<CreditIssuer>);
                }
                proof_with! { |= Tracked(refused) }
                Err(StorageError)
            };
        }
        proof_decl! { let tracked initial; }
        verus_exec_expr! {{
            let ghost first_view = startup.1@;
            let ghost original_links = startup.0;
            let tracked (mut remaining_links, mut view) = startup;
            let tracked mut owners = Map::tracked_empty();
            let tracked mut permits = permits;
            proof { ThreadView::contains_refl(view@); }
            let mut idx = 0u32;
            while idx < capacity
                invariant
                    idx <= capacity,
                    values@.len() == idx,
                    initial_slots(values@, directory, catalog.id(), owners, view@),
                    pending_actors(permits, catalog.id(), idx as nat, capacity as nat),
                    pending_links(directory, original_links, 0, capacity as nat, first_view),
                    pending_links(directory, remaining_links, idx as nat, capacity as nat, first_view),
                    forall|i: nat| #[trigger] remaining_links.dom().contains(i) ==> remaining_links[i] == original_links[i],
                    forall|i: nat| i < idx ==> (#[trigger] owners[i]).link == original_links[i],
                    view@.contains(first_view),
                decreases capacity - idx,
            {
                let ghost prior_values = values@;
                let ghost prior_owners = owners;
                let ghost prior_view = view@;
                let (word, Tracked(point), Tracked(next_view), Ghost(at)) =
                    PAtomicWeakU64::new_incl(0, Tracked(view));
                values.push(word);
                proof {
                    let index = idx as nat;
                    assert(remaining_links.dom().contains(index));
                    let tracked link = remaining_links.tracked_remove(index);
                    ThreadView::contains_trans(next_view@, prior_view, first_view);
                    link.point.get_timestamp_monotonic(next_view@, first_view);
                    assert(permits.0.dom().contains(index) && permits.1.dom().contains(index));
                    assert(permits.0.map()[index] == ActorPhase::Outside(idx));
                    assert(permits.1.map()[index].is_none());
                    let tracked actor = permits.0.remove(index);
                    let tracked raw = permits.1.remove(index);
                    let tracked actors = SlotActors { actor, raw };
                    assert(actors.matches(catalog.id(), ActorPhase::Outside(idx)));
                    let tracked owner = SlotCustody {
                        word: ValueOwner { point, at, value: 0 }, link, actors,
                    };
                    assert(owner.ready(values@[index as int].loc(), directory, catalog.id(), index, next_view@));
                    let ghost installed = owner;
                    owners.tracked_insert(index, owner);
                    view = next_view;
                    assert forall|i: nat| i < values@.len() implies {
                        let owner = #[trigger] owners[i];
                        &&& owner.ready(values@[i as int].loc(), directory, catalog.id(), i, view@)
                        &&& owner.word.value == 0
                        &&& owner.actors.actor.key() == i
                    } by {
                        if i == index {
                            assert(owners[i] == installed);
                        } else {
                            assert(values@[i as int] == prior_values[i as int]);
                            assert(owners[i] == prior_owners[i]);
                            owners[i].seen_after(values@[i as int].loc(), directory, catalog.id(), i, prior_view, view@);
                        }
                    }
                }
                idx += 1;
            }
            assert(remaining_links.dom().is_empty());
            assert(permits.0.dom().is_empty() && permits.1.dom().is_empty());
            proof { initial = (owners, view); }
        }};
        proof_decl! { let tracked (owners, view) = initial; }
        proof_decl! { let tracked issued; }
        let admission = {
            proof_with! { Ghost(credit_ns), Ghost(bitmap_ns), Ghost(locations(values@)), Ghost(directory),
            Tracked(owners), Tracked(catalog), Tracked(view) => Tracked(issued) }
            AvailableSlots::initialize(capacity, words)
        };
        proof_with! { |= Tracked((view, Some(issued))) }
        Ok(Self { admission, values })
    }

    #[inline]
    #[verus_spec(result => ensures result == self.capacity())]
    pub(super) fn len(&self) -> usize {
        self.values.len()
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(bitmap_ns): Ghost<int>, Tracked(call): Tracked<CreditCall>
            -> admission_witness: Tracked<PushAdmission>
        requires self.well_formed(bitmap_ns),
            call.instance_id() == self.identity(), call.value() == CreditRequest::Reserve,
        ensures
            final(vs)@.contains(old(vs)@),
            result is Err ==> result->Err_0 == value,
            result is Ok ==> class < CLASSES && result->Ok_0 < self.capacity(),
            class >= CLASSES ==> {
                &&& result is Err
                &&& final(vs)@ == old(vs)@
                &&& admission_witness@.invalid == Some(call)
                &&& admission_witness@.pending is None
                &&& admission_witness@.receipt is None
                &&& admission_witness@.checkout is None
            },
            class < CLASSES && result is Err ==> {
                &&& admission_witness@.invalid is None
                &&& admission_witness@.checkout is None
                &&& admission_witness@.receipt is Some
                &&& admission_witness@.pending is Some
                &&& admission_witness@.pending->Some_0.instance_id() == self.identity()
                &&& admission_witness@.pending->Some_0.element() == admission_witness@.receipt->Some_0.element()
                &&& admission_witness@.receipt->Some_0.instance_id() == self.identity()
                &&& admission_witness@.receipt->Some_0.element().0 == call.key()
                &&& admission_witness@.receipt->Some_0.element().2.full()
                &&& forall|ts: nat| #[trigger] self.credit_seen(old(vs)@, ts)
                    ==> ts < admission_witness@.receipt->Some_0.element().1
            },
            class < CLASSES && result is Ok ==> {
                &&& admission_witness@.invalid is None
                &&& admission_witness@.checkout is Some
                &&& self.acquired(result->Ok_0, admission_witness@.checkout->Some_0, final(vs)@)
                &&& admission_witness@.receipt is Some
                &&& admission_witness@.pending is Some
                &&& admission_witness@.pending->Some_0.instance_id() == self.identity()
                &&& admission_witness@.pending->Some_0.element() == admission_witness@.receipt->Some_0.element()
                &&& admission_witness@.receipt->Some_0.instance_id() == self.identity()
                &&& admission_witness@.receipt->Some_0.element().0 == call.key()
                &&& admission_witness@.receipt->Some_0.element().2.granted()
                &&& forall|ts: nat| #[trigger] self.credit_seen(old(vs)@, ts)
                    ==> ts < admission_witness@.receipt->Some_0.element().1
            },
    )]
    pub(super) fn acquire<const CLASSES: usize>(
        &self,
        class: usize,
        value: u64,
    ) -> Result<u32, u64> {
        proof_decl! { let tracked admission_witness; }
        let result = {
            proof_with! { Tracked(vs), Ghost(bitmap_ns), Tracked(call) => Tracked(admission_witness) }
            self.admission.acquire_for_class::<CLASSES>(class, value)
        };
        proof_with! { |= Tracked(admission_witness) }
        result
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the publication and slot custody"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(checkout): Tracked<SlotCheckout>
            -> published: Tracked<(PublishedValue, LinkOwner, SlotActors)>
        requires self.checked_out(idx, checkout, old(vs)@),
        ensures
            self.published(idx, published@.0),
            published@.0.lease.value_owner().value == value,
            published@.1 == checkout.link,
            published@.2 == checkout.actors,
            published@.2.matches(self.slot_actor_id(), ActorPhase::Reserved(idx)),
            self.owns_link(idx, published@.1, final(vs)@),
            final(vs)@ == published@.0.view,
            final(vs)@.contains(old(vs)@),
        no_unwind
    )]
    pub(super) fn write(&self, idx: u32, value: u64) {
        proof_decl! { let tracked published; }
        verus_exec_expr! {{
            let tracked SlotCheckout { lease, link, actors } = checkout;
            let ghost original = lease;
            let ghost prior = lease.value_owner();
            let ghost before = vs@;
            let tracked SlotLease { claim, word } = lease;
            let tracked mut point = word.point;
            let Ghost(write) = self.values[idx as usize].store(value, Ordering::Relaxed, Tracked(vs), Tracked(&mut point));
            proof {
                let tracked word = ValueOwner::record_store(prior, point, before, vs@, value, write);
                let tracked lease = SlotLease { claim, word };
                lease.preserves_claim(original);
                assert(self.owns(idx, lease));
                assert(vs@.contains(lease.released_view()));
                link.point.get_timestamp_monotonic(vs@, before);
                published = (PublishedValue { lease, view: vs@ }, link, actors);
            }
        }};
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(value): Tracked<&PublishedValue>
        requires self.published(idx, *value), old(vs)@.contains(value.view),
        ensures result == value.lease.value_owner().value, final(vs)@.contains(old(vs)@),
        no_unwind
    )]
    pub(super) fn read(&self, idx: u32) -> u64 {
        verus_exec_expr! {{
            let ghost before = vs@;
            proof { value.lease.word.seen_after(value.view, before); }
            let (result, Ghost(read)) = self.values[idx as usize].load(Ordering::Relaxed, Tracked(vs), Tracked(&value.lease.word.point));
            proof {
                value.lease.word.exact_load(before, vs@, result, read.timestamp, read.message_view);
            }
            result
        }}
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the credit and publication receipts"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(bitmap_ns): Ghost<int>,
            Tracked(lease): Tracked<SlotLease>, Tracked(link): Tracked<LinkOwner>,
            Tracked(actors): Tracked<SlotActors>, Tracked(call): Tracked<CreditCall> -> returned: Tracked<SlotReturn>
        requires self.well_formed(bitmap_ns), self.owns(idx, lease),
            lease.value_owner().seen(old(vs)@), old(vs)@.contains(lease.released_view()),
            self.owns_link(idx, link, old(vs)@),
            actors.matches(self.slot_actor_id(), ActorPhase::Returning(idx)),
            call.instance_id() == self.identity(), call.value() == CreditRequest::Return,
        ensures
            returned@.receipt.instance_id() == self.identity(),
            returned@.receipt.element().0 == call.key(),
            returned@.receipt.element().2.returned_slot == Some(idx as nat),
            returned@.publication.instance_id() == self.identity(),
            returned@.publication.element().0 == idx,
            returned@.publication.element().1.1.contains(old(vs)@),
            final(vs)@.contains(old(vs)@),
            self.credit_seen(final(vs)@, returned@.receipt.element().1),
        no_unwind
    )]
    pub(super) fn release(&self, idx: u32) {
        proof_decl! { let tracked returned; }
        proof_with! { Tracked(vs), Ghost(bitmap_ns), Tracked(lease), Tracked(link), Tracked(actors), Tracked(call) => Tracked(returned) }
        self.admission.release(idx);
        proof_with! { |= Tracked(returned) }
        ()
    }
}
