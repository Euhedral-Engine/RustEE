// verus: proven
//! Charges and acquisition receipts for reusable epoch counts.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use super::super::encoding::FIRST_EPOCH;
use super::super::epoch::Epoch;
use super::super::references::ReferenceCount;
use super::backings::{ChargeKey, ChargeRole, ChargeTicket, RecordSupport};
use super::chain::LinkDirectory;
use super::epoch_word::{EpochAccess, EpochReset};
use super::id_start::id_start as IdStart;
use super::metadata::{EpochSlot, MetadataBinding, MetadataKey};
use super::refs_history::RefRegion;

use super::epoch_charges::epoch_charges;

euhedral_weak_memory::objective_tokens!(epoch_refs {
    Instance,
    state,
    live,
    release_rights,
    zero,
    publications
});

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool::banked_lifo) type RetainEvent = (u64, AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData);
pub(in crate::pool::banked_lifo) type RetainedEpoch = (EpochLease, Ghost<RetainEvent>);

pub(in crate::pool::banked_lifo) ghost struct EpochStartPublication {
    pub entered: ThreadView,
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: StoreData,
}

impl EpochStartPublication {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, key: MetadataKey, prior_zero: (nat, ThreadView), invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.entered.contains(invoked)
        &&& self.before.loc() == key.refs.0 && self.after.loc() == key.refs.0
        &&& self.before.hist().is_max_timestamp(prior_zero.0)
        &&& self.before.hist().value(prior_zero.0) == 0
        &&& self.before.hist().thread_view(prior_zero.0) == prior_zero.1
        &&& prior_zero.0 < self.event.timestamp
        &&& self.after.hist().is_max_timestamp(self.event.timestamp)
        &&& self.after.hist().value(self.event.timestamp) == 1
        &&& self.event.order == Ordering::Release
        &&& store_release(self.before, self.after, self.entered, returned, 1,
            self.event.timestamp, self.event.message_view)
    }
}

pub ghost struct EpochPhase {
    pub region: RefRegion,
    pub charges: Set<int>,
    pub publication: ThreadView,
    pub assignments: Map<int, epoch_charges::slots>,
    pub anchor: Option<int>,
    pub slot: Option<EpochSlot>,
}

pub ghost struct EpochPublication {
    pub key: MetadataKey,
    pub binding: Option<MetadataBinding>,
    pub reset: EpochReset,
    pub view: ThreadView,
}

impl EpochPublication {
    pub open spec fn associates(self, slot: EpochSlot) -> bool {
        self.key == slot.key() && self.reset == slot.reset() && self.binding == Some(slot.binding())
    }
}

pub tracked struct EpochLease {
    pub tracked pin: epoch_refs::live,
    pub tracked permit: Option<ChargeTicket>,
    pub ghost backing: InstanceId,
    pub tracked origin: epoch_refs::publications,
    pub tracked registry: IdStart::ready,
    pub ghost point: AtomicPointsTo<u64>,
}

impl EpochLease {
    pub(in crate::pool::banked_lifo) open spec fn written(self) -> ThreadView { self.origin.value().view }

    pub(in crate::pool::banked_lifo) open spec fn charge_key(self) -> ChargeKey {
        let origin = self.origin.value();
        ChargeKey {
            epoch: EpochIdentity { key: origin.key, birth: Some(self.pin.element().1) },
            pending: origin.reset.pending.unwrap(),
            number: self.pin.element().0,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn matching_permit(self, permit: ChargeTicket) -> bool {
        permit.key() == self.charge_key() && permit.instance_id() == self.backing
    }

    pub(in crate::pool::banked_lifo) open spec fn idle(self) -> bool {
        self.permit.is_some() && self.matching_permit(self.permit.unwrap())
            && self.permit.unwrap().value() == ChargeRole::Idle
    }

    pub(in crate::pool::banked_lifo) closed spec fn registered(self) -> bool {
        &&& self.origin.value().binding.is_some()
        &&& self.origin.value().binding.unwrap().key == self.origin.value().key
        &&& self.origin.value().binding.unwrap().registered_by(self.registry)
    }

    pub(in crate::pool::banked_lifo) proof fn registration(tracked &self)
        -> (tracked ready: IdStart::ready)
        requires self.registered(),
        ensures
            ready == self.registry, self.origin.value().binding.is_some(),
            self.origin.value().binding.unwrap().key == self.origin.value().key,
            self.origin.value().binding.unwrap().registered_by(ready),
    {
        self.registry.clone()
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_registration(tracked &self, tracked prior: &Self)
        requires prior.registered(), self.origin == prior.origin, self.registry == prior.registry,
        ensures self.registered(),
    {}

    pub(in crate::pool::banked_lifo) proof fn establish_registration(tracked &self)
        requires
            self.origin.value().binding.is_some(),
            self.origin.value().binding.unwrap().key == self.origin.value().key,
            self.origin.value().binding.unwrap().registered_by(self.registry),
        ensures self.registered(),
    {}

    pub(in crate::pool::banked_lifo) open spec fn acquired(
        self, key: MetadataKey, view: ThreadView,
    ) -> bool {
        let generation = self.pin.element().1;
        &&& self.origin.value().key == key
        &&& self.registered()
        &&& self.permit.is_some() ==> self.matching_permit(self.permit.unwrap())
        &&& self.pin.instance_id() == key.refs.1
        &&& self.origin.instance_id() == key.refs.1 && self.origin.key() == generation
        &&& self.point.loc() == key.refs.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= generation
        &&& self.point.hist().contains_timestamp(generation)
        &&& self.point.hist().thread_view(generation) == self.written()
        &&& view.contains(self.written())
        &&& self.origin.value().reset.initialized() && self.origin.value().reset.live()
        &&& self.origin.value().reset.pending.is_some() && self.origin.value().reset.domain.is_some() && self.origin.value().reset.birth == Some(generation)
        &&& self.origin.value().reset.seen(self.written())
    }
}

pub ghost struct EpochIdentity {
    pub key: MetadataKey,
    pub birth: Option<nat>,
}

impl EpochIdentity {
    pub(in crate::pool::banked_lifo) open spec fn index(self) -> usize {
        if self.birth.is_some() { self.key.index } else { FIRST_EPOCH }
    }
}

pub tracked struct EpochLifetime {
    tracked counted: Option<EpochLease>,
    ghost permanent: Option<EpochPublication>,
}

impl EpochLifetime {
    pub closed spec fn pin(self) -> Option<EpochLease> { self.counted }

    pub closed spec fn inline_origin(self) -> EpochPublication { self.permanent.unwrap() }

    pub open spec fn identity(self) -> EpochIdentity {
        if self.pin().is_some() {
            let pin = self.pin().unwrap();
            EpochIdentity { key: pin.origin.value().key, birth: Some(pin.pin.element().1) }
        } else {
            EpochIdentity { key: self.inline_origin().key, birth: None }
        }
    }

    pub open spec fn charge(self) -> Option<int> {
        if self.pin().is_some() { Some(self.pin().unwrap().pin.element().0) } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn domain(self) -> Option<(LinkDirectory, u32)> {
        if self.pin().is_some() {
            self.pin().unwrap().origin.value().reset.domain
        } else {
            self.inline_origin().reset.domain
        }
    }

    pub open spec fn reset(self) -> EpochReset {
        if self.pin().is_some() {
            self.pin().unwrap().origin.value().reset
        } else {
            self.inline_origin().reset
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn pending_id(self) -> Option<InstanceId> {
        if self.pin().is_some() {
            self.pin().unwrap().origin.value().reset.pending
        } else {
            self.inline_origin().reset.pending
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn idle(self) -> bool {
        self.pin().is_none() || self.pin().unwrap().idle()
    }

    pub open spec fn backing(self) -> Option<InstanceId> {
        if self.pin().is_some() { Some(self.pin().unwrap().backing) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn replace_permit(
        tracked &mut self, tracked new: Option<ChargeTicket>, view: ThreadView,
    ) -> (tracked previous: Option<ChargeTicket>)
        requires
            old(self).seen(view), old(self).pin().is_some(),
            new.is_some() ==> old(self).pin().unwrap().matching_permit(new.unwrap()),
        ensures
            final(self).seen(view), final(self).pin().is_some(),
            previous == old(self).pin().unwrap().permit, final(self).pin().unwrap().permit == new,
            previous.is_some() ==> final(self).pin().unwrap().matching_permit(previous.unwrap()),
            final(self).identity() == old(self).identity(), final(self).reset() == old(self).reset(),
            final(self).charge() == old(self).charge(), final(self).backing() == old(self).backing(),
            final(self).pin().unwrap().pin == old(self).pin().unwrap().pin,
            final(self).pin().unwrap().origin == old(self).pin().unwrap().origin,
            final(self).pin().unwrap().registry == old(self).pin().unwrap().registry,
            final(self).pin().unwrap().point == old(self).pin().unwrap().point,
    {
        let tracked mut counted = self.counted.tracked_take();
        let tracked previous;
        if counted.permit.is_some() {
            previous = Some(counted.permit.tracked_take());
        } else {
            previous = None;
        }
        counted.permit = new;
        self.counted = Some(counted);
        previous
    }

    pub(in crate::pool::banked_lifo) closed spec fn seen(self, view: ThreadView) -> bool {
        if self.counted.is_some() {
            let pin = self.counted.unwrap();
            pin.acquired(pin.origin.value().key, view)
        } else {
            let origin = self.inline_origin();
            &&& self.permanent.is_some()
            &&& origin.key.is_epoch
            &&& origin.reset.initialized() && origin.reset.live() && origin.reset.seen(origin.view)
            &&& origin.reset.pending.is_some() && origin.reset.domain.is_some() && origin.reset.birth.is_none()
            &&& view.contains(origin.view)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn inline(epoch: &Epoch, view: ThreadView) -> (tracked result: Self)
        requires epoch.wf(), epoch.initial_seen(view),
        ensures
            result.seen(view), result.identity().birth.is_none(),
            result.identity().key == epoch.key(), result.identity().index() == FIRST_EPOCH,
            result.pending_id() == epoch.access_pending_id(EpochAccess::Permanent),
            result.domain() == epoch.access_domain(EpochAccess::Permanent),
            result.reset() == epoch.access_reset(EpochAccess::Permanent),
    {
        let publication = epoch.inline_publication(view);
        Self { counted: None, permanent: Some(publication) }
    }

    pub(in crate::pool::banked_lifo) proof fn counted(
        tracked pin: EpochLease, key: MetadataKey, view: ThreadView,
    ) -> (tracked retained: Self)
        requires pin.acquired(key, view),
        ensures retained.seen(view), retained.identity().key == key,
            retained.identity().birth == Some(pin.pin.element().1), retained.charge() == Some(pin.pin.element().0),
            retained.pin() == Some(pin), retained.idle() == pin.idle(),
            retained.pending_id() == pin.origin.value().reset.pending,
            retained.domain() == pin.origin.value().reset.domain, retained.reset() == pin.origin.value().reset,
    {
        Self { counted: Some(pin), permanent: None }
    }

    pub(in crate::pool::banked_lifo) proof fn clone_inline(tracked &self, view: ThreadView) -> (tracked copied: Self)
        requires self.identity().birth.is_none(), self.seen(view),
        ensures copied.identity() == self.identity(), copied.seen(view), copied.charge().is_none(),
            copied.reset() == self.reset(),
    {
        Self { counted: None, permanent: self.permanent }
    }

    pub(in crate::pool::banked_lifo) proof fn project_allocator(tracked &self, view: ThreadView)
        -> (tracked ready: IdStart::ready)
        requires self.seen(view), self.identity().birth.is_some(),
        ensures
            self.pin().is_some(), ready == self.pin().unwrap().registry,
            ready.instance_id() == self.identity().key.registry, self.identity().index() < ready.value().0,
            ready.value().2.get(self.identity().index() as nat) == Some(self.identity().key),
    {
        let tracked pin = self.borrow_pin(view);
        pin.registration()
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_pin(tracked &self, view: ThreadView) -> (tracked pin: &EpochLease)
        requires self.identity().birth.is_some(), self.seen(view),
        ensures pin == self.pin().unwrap(),
            pin.acquired(self.identity().key, view), pin.pin.element().1 == self.identity().birth.unwrap(),
            pin.origin.value().reset == self.reset(),
    {
        self.counted.tracked_borrow()
    }

    pub(in crate::pool::banked_lifo) proof fn into_pin(tracked self, view: ThreadView) -> (tracked pin: EpochLease)
        requires self.identity().birth.is_some(), self.seen(view),
        ensures pin == self.pin().unwrap(),
            pin.acquired(self.identity().key, view), pin.pin.element().1 == self.identity().birth.unwrap(),
            pin.origin.value().reset == self.reset(),
            self.charge() == Some(pin.pin.element().0),
    {
        self.counted.tracked_unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, prior: ThreadView, later: ThreadView)
        requires self.seen(prior), later.contains(prior),
        ensures self.seen(later),
    {
        if self.pin().is_some() {
            self.pin().unwrap().point.get_timestamp_monotonic(later, prior);
        }
    }
}

pub(in crate::pool::banked_lifo) tracked enum RetainOrigin<'a> {
    Lifetime(tracked &'a EpochLifetime),
    Record(tracked &'a ReferenceCount, tracked &'a RecordSupport, ghost u64),
}

impl RetainOrigin<'_> {
    pub(in crate::pool::banked_lifo) open spec fn identity(self) -> EpochIdentity {
        match self {
            Self::Lifetime(epoch) => epoch.identity(),
            Self::Record(_, support, _) => support.snapshot().unwrap().publication.value().epoch,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn reset(self) -> EpochReset {
        match self {
            Self::Lifetime(epoch) => epoch.reset(),
            Self::Record(_, support, _) => support.snapshot().unwrap().publication.value().epoch_reset,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn record_namespace(self) -> Option<int> {
        match self {
            Self::Lifetime(_) => None,
            Self::Record(count, _, _) => Some(count.namespace()),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, backing: InstanceId, view: ThreadView) -> bool {
        match self {
            Self::Lifetime(epoch) => epoch.seen(view),
            Self::Record(count, support, amount) => {
                &&& count.wf() && count.backing_id() == backing
                &&& support.for_registry(backing) && support.snapshot().is_some()
                &&& support.snapshot().unwrap().acquired(count, view, amount)
                &&& self.identity().birth.is_some()
            },
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, backing: InstanceId, before: ThreadView, after: ThreadView)
        requires self.seen(backing, before), after.contains(before),
        ensures self.seen(backing, after),
    {
        match self {
            Self::Lifetime(epoch) => epoch.forward(before, after),
            Self::Record(count, support, amount) => support.snapshot().unwrap().forward(count, before, after, *amount),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn clone_inline(
        tracked &self, backing: InstanceId, view: ThreadView,
    ) -> (tracked epoch: EpochLifetime)
        requires self.seen(backing, view), self.identity().birth.is_none(),
        ensures epoch.seen(view), epoch.identity() == self.identity(),
            epoch.reset() == self.reset(), epoch.charge().is_none(), epoch.idle(), epoch.backing().is_none(),
    {
        match self {
            Self::Lifetime(epoch) => epoch.clone_inline(view),
            Self::Record(_, _, _) => proof_from_false(),
        }
    }
}

pub(in crate::pool::banked_lifo) tracked struct EpochZero {
    pub tracked zero: epoch_refs::zero,
    pub tracked retired: Option<epoch_refs::publications>,
    pub ghost point: AtomicPointsTo<u64>,
}

impl EpochZero {
    pub(in crate::pool::banked_lifo) open spec fn acquired(
        self, key: (CellId, InstanceId), view: ThreadView,
    ) -> bool {
        &&& self.zero.instance_id() == key.1
        &&& self.point.loc() == key.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.zero.value().0
        &&& view.contains(self.zero.value().1)
        &&& self.retired.is_some() ==> {
            let origin = self.retired.unwrap();
            &&& origin.instance_id() == key.1 && origin.key() < self.zero.value().0
            &&& view.contains(origin.value().view)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, key: (CellId, InstanceId), before: ThreadView, after: ThreadView,
    )
        requires self.acquired(key, before), after.contains(before),
        ensures self.acquired(key, after),
    {
        self.point.get_timestamp_monotonic(after, before);
    }

}

pub(in crate::pool::banked_lifo) proof fn room(
    existing: Set<int>, count: nat, limit: int, key: int,
)
    requires
        0 <= limit <= u64::MAX,
        0 <= key < limit,
        count == existing.len(), !existing.contains(key),
        forall|id: int| #[trigger] existing.contains(id) ==> 0 <= id < limit,
    ensures count < limit,
{
    let all = Set::<int>::range(0, limit);
    range_set_properties(0int, limit);
    let next = existing.insert(key);
    assert(next.subset_of(all)) by {
        assert forall|other: int| #[trigger] next.contains(other) implies all.contains(other) by {}
    };
    assert(next.len() == count + 1);
    super::lemma_len_subset(next, all);
}

pub(in crate::pool::banked_lifo) open spec fn valid_charges(
    charges: Map<int, epoch_charges::slots>, instance: InstanceId, limit: int,
) -> bool {
    forall|id: int| #[trigger] charges.dom().contains(id) ==> {
        &&& 0 <= id < limit
        &&& charges[id].instance_id() == instance
        &&& charges[id].element() == id
    }
}

} // verus!

tokenized_state_machine! {
    epoch_refs {
        fields {
            #[sharding(variable)]
            pub state: EpochPhase,
            #[sharding(set)]
            pub live: Set<(int, nat)>,
            #[sharding(set)]
            pub release_rights: Set<(int, nat)>,
            #[sharding(option)]
            pub zero: Option<(nat, ThreadView)>,
            #[sharding(storage_map)]
            pub assigned: Map<int, epoch_charges::slots>,
            #[sharding(storage_option)]
            pub held_slot: Option<EpochSlot>,
            #[sharding(persistent_map)]
            pub publications: Map<nat, EpochPublication>,
        }

        #[invariant]
        pub fn members(&self) -> bool {
            &&& self.release_rights == self.live
            &&& forall|id: int| #[trigger] self.state.charges.contains(id)
                <==> self.live.contains((id, self.state.region.first))
            &&& forall|pin: (int, nat)| #[trigger] self.live.contains(pin)
                ==> pin.1 == self.state.region.first && self.state.charges.contains(pin.0)
        }

        #[invariant]
        pub fn charges_match(&self) -> bool {
            &&& self.assigned == self.state.assignments
            &&& match self.state.anchor {
                Some(number) => self.state.charges.contains(number)
                    && self.assigned.dom() == self.state.charges.remove(number),
                None => self.assigned.dom() == self.state.charges,
            }
        }

        #[invariant]
        pub fn published(&self) -> bool {
            &&& forall|birth: nat| #[trigger] self.publications.dom().contains(birth) ==> birth <= self.state.region.first
            &&& !self.state.charges.is_empty() ==> {
                let birth = self.state.region.first;
                &&& self.publications.dom().contains(birth)
                &&& self.state.slot.is_some()
                &&& self.publications[birth].associates(self.state.slot.unwrap())
                &&& self.publications[birth].view == self.state.publication
            }
        }

        #[invariant]
        pub fn shared_slot(&self) -> bool {
            self.held_slot == self.state.slot && self.held_slot.is_some() == !self.state.charges.is_empty()
        }

        #[invariant]
        pub fn vacant(&self) -> bool {
            &&& self.zero.is_some() == self.state.charges.is_empty()
            &&& self.zero.is_some() ==> {
                &&& self.zero.unwrap() == (self.state.region.first, self.state.publication)
                &&& self.state.region.last == self.state.region.first
            }
        }

        init! {
            new(start: nat, view: ThreadView) {
                init state = EpochPhase {
                    region: RefRegion { first: start, last: start },
                    charges: Set::empty(), publication: view, assignments: Map::empty(), anchor: None, slot: None,
                };
                init live = Set::empty();
                init release_rights = Set::empty();
                init zero = Some((start, view));
                init assigned = Map::empty();
                init publications = Map::empty();
                init held_slot = None;
            }
        }

        transition! {
            publish(id: int, birth: nat, view: ThreadView, prior: (nat, ThreadView), charge: epoch_charges::slots, slot: EpochSlot) {
                require birth > pre.state.region.first;
                remove zero -= Some(prior);
                add live += set { (id, birth) };
                add release_rights += set { (id, birth) };
                deposit assigned += [id => charge];
                add publications (union)= [birth => EpochPublication { key: slot.key(), binding: Some(slot.binding()), reset: slot.reset(), view }];
                deposit held_slot += Some(slot);
                update state = EpochPhase {
                    region: RefRegion { first: birth, last: birth },
                    charges: Set::empty().insert(id), publication: view,
                    assignments: Map::empty().insert(id, charge), anchor: None, slot: Some(slot),
                };
            }
        }

        transition! {
            publish_anchored(id: int, birth: nat, view: ThreadView, prior: (nat, ThreadView), slot: EpochSlot) {
                require birth > pre.state.region.first;
                remove zero -= Some(prior);
                add live += set { (id, birth) };
                add release_rights += set { (id, birth) };
                add publications (union)= [birth => EpochPublication {
                    key: slot.key(), binding: Some(slot.binding()), reset: slot.reset(), view,
                }];
                deposit held_slot += Some(slot);
                update state = EpochPhase {
                    region: RefRegion { first: birth, last: birth },
                    charges: Set::empty().insert(id), publication: view,
                    assignments: Map::empty(), anchor: Some(id), slot: Some(slot),
                };
            }
        }

        transition! {
            retain(id: int, region: RefRegion, charge: epoch_charges::slots) {
                require !pre.state.charges.is_empty();
                require region.first == pre.state.region.first;
                require !pre.state.charges.contains(id);
                add live += set { (id, region.first) };
                add release_rights += set { (id, region.first) };
                deposit assigned += [id => charge];
                update state = EpochPhase {
                    region, charges: pre.state.charges.insert(id),
                    assignments: pre.state.assignments.insert(id, charge), ..pre.state
                };
            }
        }

        transition! {
            release_some(id: int, region: RefRegion) {
                require pre.state.anchor != Some(id);
                remove live -= set { (id, pre.state.region.first) };
                remove release_rights -= set { (id, pre.state.region.first) };
                withdraw assigned -= [id => pre.state.assignments[id]];
                let left = pre.state.charges.remove(id);
                require !left.is_empty() && region.first == pre.state.region.first;
                update state = EpochPhase {
                    region, charges: left, assignments: pre.state.assignments.remove(id), ..pre.state
                };
            }
        }

        transition! {
            release_last(id: int, region: RefRegion, message: ThreadView) {
                require pre.state.anchor.is_none();
                remove live -= set { (id, pre.state.region.first) };
                remove release_rights -= set { (id, pre.state.region.first) };
                withdraw assigned -= [id => pre.state.assignments[id]];
                let left = pre.state.charges.remove(id);
                let assignments = pre.state.assignments.remove(id);
                require left.is_empty() && region.first > pre.state.region.first && region.last == region.first;
                add zero += Some((region.first, message));
                withdraw held_slot -= Some(pre.state.slot.unwrap());
                update state = EpochPhase { region, charges: left, publication: message, assignments, anchor: None, slot: None };
            }
        }

        transition! {
            release_anchor(id: int, next: int, region: RefRegion) {
                require pre.state.anchor == Some(id) && id != next;
                require pre.state.charges.contains(next) && region.first == pre.state.region.first;
                remove live -= set { (id, pre.state.region.first) };
                remove release_rights -= set { (id, pre.state.region.first) };
                withdraw assigned -= [next => pre.state.assignments[next]];
                update state = EpochPhase {
                    region, charges: pre.state.charges.remove(id),
                    assignments: pre.state.assignments.remove(next), anchor: Some(next), ..pre.state
                };
            }
        }

        transition! {
            release_last_anchor(id: int, region: RefRegion, message: ThreadView) {
                require pre.state.anchor == Some(id);
                remove live -= set { (id, pre.state.region.first) };
                remove release_rights -= set { (id, pre.state.region.first) };
                let left = pre.state.charges.remove(id);
                require left.is_empty() && region.first > pre.state.region.first && region.last == region.first;
                add zero += Some((region.first, message));
                withdraw held_slot -= Some(pre.state.slot.unwrap());
                update state = EpochPhase {
                    region, charges: left, publication: message, assignments: Map::empty(), anchor: None, slot: None,
                };
            }
        }

        property! {
            right_is_live(pin: (int, nat)) {
                have release_rights >= set { pin };
                assert(pin.1 == pre.state.region.first && pre.state.charges.contains(pin.0));
            }
        }

        property! {
            live_slot(slot: EpochSlot) {
                require pre.state.slot == Some(slot);
                guard held_slot >= Some(slot);
            }
        }

        property! {
            current(pin: (int, nat), origin: EpochPublication) {
                have live >= set { pin };
                have publications >= [pin.1 => origin];
                assert(pin.1 == pre.state.region.first);
                assert(pre.state.charges.contains(pin.0));
                assert(pre.state.publication == origin.view && origin.associates(pre.state.slot.unwrap())) by {
                    assert(pre.publications.dom().contains(pin.1));
                    assert(pre.publications[pin.1] == origin);
                };
            }
        }

        property! {
            guard_charge(id: int, saved: epoch_charges::slots) {
                require pre.state.assignments.dom().contains(id) && pre.state.assignments[id] == saved;
                guard assigned >= [id => saved];
            }
        }

        property! {
            current_zero(receipt: (nat, ThreadView)) {
                have zero >= Some(receipt);
                assert(pre.state.charges.is_empty() && receipt == (pre.state.region.first, pre.state.publication));
                assert(pre.state.region.last == pre.state.region.first);
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, start: nat, view: ThreadView) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, id: int, birth: nat, view: ThreadView, prior: (nat, ThreadView), charge: epoch_charges::slots, slot: EpochSlot) {
            assert(!pre.publications.dom().contains(birth));
            assert(pre.assigned =~= Map::empty());
            assert(pre.live.is_empty()) by {
                assert forall|pin: (int, nat)| #[trigger] pre.live.contains(pin) implies false by {
                    assert(pre.state.charges.contains(pin.0));
                }
            };
        }

        #[inductive(publish_anchored)]
        fn publish_anchored_inductive(pre: Self, post: Self, id: int, birth: nat, view: ThreadView, prior: (nat, ThreadView), slot: EpochSlot) {
            assert(!pre.publications.dom().contains(birth));
            assert(pre.assigned =~= Map::empty());
            assert(post.assigned.dom() =~= post.state.charges.remove(id));
            assert(pre.live.is_empty()) by {
                assert forall|pin: (int, nat)| #[trigger] pre.live.contains(pin) implies false by {
                    assert(pre.state.charges.contains(pin.0));
                }
            };
        }

        #[inductive(retain)]
        fn retain_inductive(pre: Self, post: Self, id: int, region: RefRegion, charge: epoch_charges::slots) {
            match pre.state.anchor {
                Some(anchor) => {
                    assert(anchor != id);
                    assert(pre.assigned.dom().insert(id) =~= post.state.charges.remove(anchor));
                    assert(post.assigned.dom() =~= post.state.charges.remove(anchor));
                },
                None => assert(post.assigned.dom() =~= post.state.charges),
            }
        }

        #[inductive(release_some)]
        fn release_some_inductive(pre: Self, post: Self, id: int, region: RefRegion) {
            match pre.state.anchor {
                Some(anchor) => {
                    assert(anchor != id);
                    assert(pre.assigned.dom().remove(id) =~= post.state.charges.remove(anchor));
                    assert(post.assigned.dom() =~= post.state.charges.remove(anchor));
                },
                None => assert(post.assigned.dom() =~= post.state.charges),
            }
        }

        #[inductive(release_anchor)]
        fn release_anchor_inductive(pre: Self, post: Self, id: int, next: int, region: RefRegion) {
            assert(post.assigned.dom() =~= pre.state.charges.remove(id).remove(next));
        }

        #[inductive(release_last_anchor)]
        fn release_last_anchor_inductive(pre: Self, post: Self, id: int, region: RefRegion, message: ThreadView) {
            assert(pre.assigned =~= Map::empty());
            assert forall|pin: (int, nat)| !#[trigger] post.live.contains(pin) by {
                if post.live.contains(pin) {
                    assert(pre.live.contains(pin));
                    assert(pin.1 == pre.state.region.first);
                    assert(pre.state.charges.contains(pin.0));
                    assert(pin.0 == id);
                    assert(pin == (id, pre.state.region.first));
                }
            };
        }

        #[inductive(release_last)]
        fn release_last_inductive(pre: Self, post: Self, id: int, region: RefRegion, message: ThreadView) {
            if post.state.charges.is_empty() {
                assert forall|pin: (int, nat)| !#[trigger] post.live.contains(pin) by {
                    if post.live.contains(pin) {
                        assert(pre.live.contains(pin));
                        assert(pin.1 == pre.state.region.first);
                        assert(pre.state.charges.contains(pin.0));
                        assert(pin.0 == id);
                        assert(pin == (id, pre.state.region.first));
                    }
                };
            }
        }
    }
}
