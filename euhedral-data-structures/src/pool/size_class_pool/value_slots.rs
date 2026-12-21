// verus: proven
//! Preallocated value storage and its slot admission and handoff.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

use super::available_slots::AvailableSlots;
#[cfg(verus_keep_ghost)]
pub(super) use super::available_slots::values::PublishedValue;
#[cfg(verus_keep_ghost)]
use super::available_slots::values::{ValueOwner, initial_values, locations};
#[cfg(verus_keep_ghost)]
pub(super) use super::available_slots::{
    CreditCall, CreditIssuer, PushAdmission, SlotLease, SlotReturn,
};
use crate::pool::banked_lifo::StorageError;

verus! {

broadcast use euhedral_weak_memory::atomic_weak::group_view_history;

pub(super) struct ValueSlots {
    admission: AvailableSlots,
    values: Vec<PAtomicWeakU64>,
}

impl ValueSlots {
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
        tracked &self, tracked issuer: &mut CreditIssuer, request: Option<nat>, bitmap_ns: int,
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
        with Ghost(credit_ns): Ghost<int>, Ghost(bitmap_ns): Ghost<int> -> issuer: Tracked<Option<CreditIssuer>>
        requires capacity > 0,
        ensures
            result.is_ok() == issuer@.is_some(),
            result.is_ok() ==> {
                let slots = result->Ok_0;
                &&& slots.well_formed(bitmap_ns)
                &&& slots.capacity() == capacity
                &&& slots.credit_ns() == credit_ns
                &&& issuer@.unwrap().instance_id() == slots.identity()
                &&& issuer@.unwrap().value() == 0
            },
    )]
    pub(super) fn allocate(capacity: u32) -> Result<Self, StorageError> {
        let reserved = AvailableSlots::reserve_words(capacity);
        if reserved.is_err() {
            return {
                proof_with! { |= Tracked(None) }
                Err(StorageError)
            };
        }
        let words = reserved.unwrap();
        let mut values = Vec::new();
        if values.try_reserve_exact(capacity as usize).is_err() {
            return {
                proof_with! { |= Tracked(None) }
                Err(StorageError)
            };
        }
        proof_decl! { let tracked initial; }
        verus_exec_expr! {{
            let tracked mut view = ViewSeen::new();
            let tracked mut owners = Map::tracked_empty();
            let mut idx = 0u32;
            while idx < capacity
                invariant
                    idx <= capacity,
                    values@.len() == idx,
                    initial_values(values@, owners, view@),
                decreases capacity - idx,
            {
                let ghost prior_values = values@;
                let ghost prior_owners = owners;
                let ghost prior_view = view@;
                let (word, Tracked(point), Tracked(next_view), Ghost(at)) =
                    PAtomicWeakU64::new_incl(0, Tracked(view));
                values.push(word);
                proof {
                    let tracked owner = ValueOwner { point, at, value: 0 };
                    owners.tracked_insert(idx as nat, owner);
                    view = next_view;
                    assert forall|i: nat| i < values@.len() implies {
                        let owner = #[trigger] owners[i];
                        &&& owner.valid(values@[i as int].loc())
                        &&& owner.value == 0
                        &&& owner.seen(view@)
                    } by {
                        if i != idx {
                            assert(values@[i as int] == prior_values[i as int]);
                            assert(owners[i] == prior_owners[i]);
                            owners[i].seen_after(prior_view, view@);
                        }
                    }
                }
                idx += 1;
            }
            proof { initial = (owners, view); }
        }};
        proof_decl! { let tracked (owners, view) = initial; }
        proof_decl! { let tracked issued; }
        let admission = {
            proof_with! { Ghost(credit_ns), Ghost(bitmap_ns), Ghost(locations(values@)), Tracked(owners), Tracked(view) => Tracked(issued) }
            AvailableSlots::initialize(capacity, words)
        };
        proof_with! { |= Tracked(Some(issued)) }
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
            call.instance_id() == self.identity(), call.value().is_none(),
        ensures
            final(vs)@.contains(old(vs)@),
            result is Err ==> result->Err_0 == value,
            match admission_witness@ {
                PushAdmission::Invalid(right) => class >= CLASSES && result is Err
                    && right == call && final(vs)@ == old(vs)@,
                PushAdmission::Full(receipt) => class < CLASSES && result is Err
                    && receipt.instance_id() == self.identity()
                    && receipt.element().0 == call.key() && receipt.element().2.full(),
                PushAdmission::Granted(lease, receipt) => class < CLASSES && result is Ok
                    && self.owns(result->Ok_0, lease) && lease.value_owner().seen(final(vs)@)
                    && final(vs)@.contains(lease.released_view())
                    && receipt.instance_id() == self.identity()
                    && receipt.element().0 == call.key() && receipt.element().2.granted(),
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
    #[allow(clippy::unused_unit, reason = "the proof returns the publication")]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<SlotLease>
            -> published: Tracked<PublishedValue>
        requires self.owns(idx, lease), lease.value_owner().seen(old(vs)@), old(vs)@.contains(lease.released_view()),
        ensures self.published(idx, published@), published@.lease.value_owner().value == value,
            final(vs)@ == published@.view, final(vs)@.contains(old(vs)@),
        no_unwind
    )]
    pub(super) fn write(&self, idx: u32, value: u64) {
        proof_decl! { let tracked published; }
        verus_exec_expr! {{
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
                published = PublishedValue { lease, view: vs@ };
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
            Tracked(lease): Tracked<SlotLease>, Tracked(call): Tracked<CreditCall>
            -> returned: Tracked<SlotReturn>
        requires self.well_formed(bitmap_ns), self.owns(idx, lease),
            lease.value_owner().seen(old(vs)@), old(vs)@.contains(lease.released_view()),
            call.instance_id() == self.identity(), call.value() == Some(idx as nat),
        ensures
            returned@.receipt.instance_id() == self.identity(),
            returned@.receipt.element().0 == call.key(),
            returned@.receipt.element().2.returned_slot == Some(idx as nat),
            returned@.publication.instance_id() == self.identity(),
            returned@.publication.element().0 == idx,
            returned@.publication.element().1.1.contains(old(vs)@),
            final(vs)@.contains(old(vs)@),
        no_unwind
    )]
    pub(super) fn release(&self, idx: u32) {
        proof_decl! { let tracked returned; }
        proof_with! { Tracked(vs), Ghost(bitmap_ns), Tracked(lease), Tracked(call) => Tracked(returned) }
        self.admission.release(idx);
        proof_with! { |= Tracked(returned) }
        ()
    }
}
