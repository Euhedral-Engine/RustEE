// verus: proven
//! Exclusive zero ownership and live reference units for a recycled record.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

use super::super::epoch::EpochRetirement;
use super::super::free_ids::FreeIds;
use super::super::record::NO_DEBT;
use super::super::references::ReferenceCount;
use super::IdStart;
use super::backings::ChargeTicket;
use super::debt_calls::{DebtCheckout, DebtResult, debt_calls};
use super::epoch_charges::epoch_charges;
use super::epoch_refs::{EpochIdentity, EpochLifetime};
use super::epoch_word::EpochReset;
use super::id_model::IdLease;
use super::lemma_multiset_empty_len;
use super::metadata::{MetadataBinding, MetadataKey};
use super::record_fields::{FieldStamp, FieldState, FieldWriter, VacantRecord};
use super::refs_history::RefRegion;

euhedral_weak_memory::objective_tokens!(ref_model {
    Instance,
    state,
    refs,
    zero,
    root_candidates,
    debt_drafts
});

verus! {

broadcast use {group_multiset_axioms, group_view_history, group_thread_view_axioms};

pub ghost struct RefState {
    pub region: RefRegion,
    pub count: nat,
    pub start_view: ThreadView,
    pub lease: Option<RecordLease>,
    pub publication: Option<RecordPublication>,
    pub units: Multiset<RefUnit>,
    pub taking_debt: Option<DebtCheckout>,
    pub attempts: Map<nat, debt_calls::issued>,
}

pub ghost struct RecordDecrement {
    pub subject: ((InstanceId, nat), RecordPublication),
    pub before: u64,
    pub prior: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub view: ThreadView,
}

impl RecordDecrement {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, count: &ReferenceCount, amount: u64, entered: ThreadView,
    ) -> bool {
        let ((id, birth), origin) = self.subject;
        &&& amount <= self.before
        &&& id == count.id() && origin.binding.key == count.key()
        &&& self.prior.hist().contains_timestamp(birth)
        &&& self.prior.hist().thread_view(birth) == origin.view
        &&& birth <= self.event.load_timestamp
        &&& self.prior.loc() == count.loc() && self.after.loc() == count.loc()
        &&& self.prior.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& self.event.success_order == Ordering::AcqRel
        &&& self.event.failure_order.is_none() && self.event.weak.is_none()
        &&& update_success(self.prior, self.after, entered, self.view,
            self.before, (self.before - amount) as u64, Ordering::AcqRel, self.event)
    }
}

pub ghost struct RecordPublication {
    pub binding: MetadataBinding,
    pub fields: FieldState,
    pub epoch: EpochIdentity,
    pub epoch_reset: EpochReset,
    pub epoch_backing: Option<InstanceId>,
    pub view: ThreadView,
}

impl RecordPublication {
    pub(in crate::pool::banked_lifo) open spec fn backed_by(self, backing: InstanceId) -> bool {
        self.epoch_backing == if self.epoch.birth.is_some() { Some(backing) } else { None }
    }
}

pub(in crate::pool::banked_lifo) open spec fn record_epoch_charge(
    key: MetadataKey, epoch: EpochLifetime, inline_charge: Option<epoch_charges::slots>,
) -> bool {
    if epoch.identity().birth.is_some() {
        &&& epoch.identity().key.budget == key.budget
        &&& epoch.charge() == Some(key.index as int)
        &&& inline_charge.is_none()
    } else {
        &&& epoch.charge().is_none()
        &&& inline_charge.is_some()
        &&& key.record_charge(inline_charge.unwrap())
    }
}

pub tracked struct RecordLease {
    ghost key: MetadataKey,
    tracked token: IdLease,
    tracked writer: FieldWriter,
    tracked registry: IdStart::ready,
    tracked epoch: Option<EpochLifetime>,
    tracked inline_charge: Option<epoch_charges::slots>,
    ghost epoch_identity: EpochIdentity,
    ghost epoch_charge: Option<int>,
}

impl RecordLease {
    pub(in crate::pool::banked_lifo) open spec fn key(self) -> MetadataKey { self.binding().key }

    pub closed spec fn fields(self) -> FieldState { self.writer@ }

    pub(in crate::pool::banked_lifo) closed spec fn writer_matches(self) -> bool { self.writer.id() == self.key.writer }

    pub closed spec fn binding(self) -> MetadataBinding {
        MetadataBinding { key: self.key, instance: self.token.instance_id(), bit: self.token.bit() }
    }

    pub(in crate::pool::banked_lifo) open spec fn matches(self, ids: &FreeIds, id: usize) -> bool {
        self.binding().matches(ids, id)
    }

    pub closed spec fn epoch(self) -> Option<EpochLifetime> { self.epoch }

    pub closed spec fn epoch_identity(self) -> EpochIdentity { self.epoch_identity }

    pub closed spec fn epoch_charge(self) -> Option<int> { self.epoch_charge }

    pub closed spec fn inline_charge(self) -> Option<epoch_charges::slots> { self.inline_charge }

    pub(in crate::pool::banked_lifo) open spec fn owns_epoch(self, view: ThreadView) -> bool {
        &&& self.epoch().is_some()
        &&& self.epoch().unwrap().identity() == self.epoch_identity()
        &&& self.epoch().unwrap().charge() == self.epoch_charge()
        &&& self.epoch().unwrap().seen(view)
        &&& record_epoch_charge(self.key(), self.epoch().unwrap(), self.inline_charge())
        &&& self.epoch_id_matches()
    }

    pub(in crate::pool::banked_lifo) open spec fn epoch_id_matches(self) -> bool {
        self.fields().epoch.point.hist().value(self.fields().epoch.last) == self.epoch_identity().index() as u64
            && (self.epoch_charge().is_some() ==> self.epoch_charge().unwrap() == self.key().index)
    }

    pub(in crate::pool::banked_lifo) open spec fn can_return_epoch(self, retired: Option<EpochRetirement>) -> bool {
        &&& self.epoch().is_none()
        &&& retired.is_some() == self.epoch_charge().is_some()
        &&& if retired.is_some() {
            &&& self.inline_charge().is_none()
            &&& retired.unwrap().matches(self.epoch_identity(), self.epoch_charge().unwrap())
            &&& self.key().record_charge(retired.unwrap().charge())
        } else {
            &&& self.epoch_identity().birth.is_none()
            &&& self.inline_charge().is_some()
            &&& self.key().record_charge(self.inline_charge().unwrap())
        }
    }

    pub open spec fn publication(self, view: ThreadView) -> RecordPublication {
        RecordPublication {
            binding: self.binding(), fields: self.fields(), epoch: self.epoch_identity(),
            epoch_reset: self.epoch().unwrap().reset(),
            epoch_backing: self.epoch().unwrap().backing(), view,
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward_epoch(tracked &self, prior: ThreadView, later: ThreadView)
        requires self.owns_epoch(prior), later.contains(prior),
        ensures self.owns_epoch(later),
    {
        let tracked epoch = self.epoch.tracked_borrow();
        epoch.forward(prior, later);
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_epoch(
        tracked &self, view: ThreadView,
    ) -> (tracked lifetime: &EpochLifetime)
        requires self.owns_epoch(view),
        ensures lifetime.seen(view), lifetime == self.epoch().unwrap(), lifetime.identity() == self.epoch_identity(),
    {
        self.epoch.tracked_borrow()
    }

    pub(in crate::pool::banked_lifo) proof fn epoch_permit(
        tracked &self, view: ThreadView,
    ) -> (tracked permit: &ChargeTicket)
        requires
            self.owns_epoch(view), self.epoch_identity().birth.is_some(),
            self.epoch().unwrap().pin().unwrap().permit.is_some(),
        ensures *permit == self.epoch().unwrap().pin().unwrap().permit.unwrap(),
    {
        let tracked epoch = self.epoch.tracked_borrow();
        let tracked pin = epoch.borrow_pin(view);
        pin.permit.tracked_borrow()
    }

    pub(in crate::pool::banked_lifo) proof fn replace_epoch_permit(
        tracked &mut self, tracked new: Option<ChargeTicket>, view: ThreadView,
    ) -> (tracked previous: Option<ChargeTicket>)
        requires
            old(self).owns_epoch(view), old(self).epoch_identity().birth.is_some(),
            new.is_some() ==> old(self).epoch().unwrap().pin().unwrap().matching_permit(new.unwrap()),
        ensures
            final(self).owns_epoch(view),
            final(self).epoch_identity() == old(self).epoch_identity(),
            final(self).epoch_charge() == old(self).epoch_charge(),
            final(self).epoch().unwrap().reset() == old(self).epoch().unwrap().reset(),
            final(self).epoch().unwrap().backing() == old(self).epoch().unwrap().backing(),
            final(self).epoch().unwrap().pin().unwrap().charge_key()
                == old(self).epoch().unwrap().pin().unwrap().charge_key(),
            final(self).epoch().unwrap().pin().unwrap().permit == new,
            previous == old(self).epoch().unwrap().pin().unwrap().permit,
            previous.is_some() ==> final(self).epoch().unwrap().pin().unwrap().matching_permit(previous.unwrap()),
            final(self).binding() == old(self).binding(),
            final(self).writer_matches() == old(self).writer_matches(),
            final(self).registered() == old(self).registered(),
            final(self).fields() == old(self).fields(), final(self).inline_charge() == old(self).inline_charge(),
    {
        let tracked mut epoch = self.epoch.tracked_take();
        let tracked previous = epoch.replace_permit(new, view);
        self.epoch = Some(epoch);
        previous
    }

    pub(in crate::pool::banked_lifo) proof fn take_epoch(
        tracked &mut self, tracked zero: &ZeroReferenceCount, view: ThreadView,
    ) -> (tracked lifetime: EpochLifetime)
        requires
            old(self).owns_epoch(view), zero.ready_at(old(self).key().refs, view),
        ensures
            lifetime == old(self).epoch().unwrap(),
            lifetime.seen(view), lifetime.identity() == old(self).epoch_identity(),
            lifetime.charge() == old(self).epoch_charge(),
            final(self).epoch().is_none(),
            final(self).epoch_identity() == old(self).epoch_identity(),
            final(self).epoch_charge() == old(self).epoch_charge(),
            final(self).inline_charge() == old(self).inline_charge(),
            final(self).binding() == old(self).binding(),
            final(self).writer_matches() == old(self).writer_matches(),
            final(self).registered() == old(self).registered(),
            final(self).fields() == old(self).fields(),
    {
        self.epoch.tracked_take()
    }

    pub(in crate::pool::banked_lifo) closed spec fn registered(self) -> bool {
        self.binding().registered_by(self.registry)
    }

    pub(in crate::pool::banked_lifo) proof fn registration(tracked &self) -> (tracked ready: &IdStart::ready)
        requires self.registered(),
        ensures self.binding().registered_by(*ready),
    {
        &self.registry
    }

    pub(in crate::pool::banked_lifo) proof fn matches_directory(
        tracked &self, ids: &FreeIds, id: usize, tracked ready: &IdStart::ready,
    )
        requires
            self.registered(), ids.wf(), ids.started(*ready),
            self.key().registry == ids.start_id(),
            self.key().index == id,
            ids.keys().dom().contains(id as nat), ids.keys()[id as nat] == self.key(),
        ensures self.matches(ids, id),
    {
        self.binding().matches_directory(ids, id, &self.registry, ready);
    }

    pub(in crate::pool::banked_lifo) proof fn from_claim(
        ids: &FreeIds, id: usize, tracked lease: IdLease, tracked writer: FieldWriter,
        tracked ready: IdStart::ready, tracked epoch: EpochLifetime, view: ThreadView,
        tracked inline_charge: Option<epoch_charges::slots>,
    ) -> (tracked result: Self)
        requires
            ids.wf(), ids.started(ready), ids.owns(id, lease), ids.keys().dom().contains(id as nat),
            !ids.keys()[id as nat].is_epoch,
            writer.id() == ids.keys()[id as nat].writer,
            epoch.seen(view), record_epoch_charge(ids.keys()[id as nat], epoch, inline_charge),
            writer@.epoch.point.hist().value(writer@.epoch.last) == epoch.identity().index() as u64,
        ensures
            result.matches(ids, id), result.key() == ids.keys()[id as nat],
            result.fields() == writer@, result.writer_matches(), result.registered(), result.owns_epoch(view),
            result.epoch() == Some(epoch), result.epoch_identity() == epoch.identity(), result.epoch_charge() == epoch.charge(),
    {
        ids.registered_key(id);
        ids.registered_word(id, ready);
        Self { key: ids.keys()[id as nat], token: lease, writer, registry: ready,
            epoch: Some(epoch), epoch_identity: epoch.identity(), epoch_charge: epoch.charge(), inline_charge }
    }

    pub(in crate::pool::banked_lifo) proof fn writer(tracked &self) -> (tracked have: &FieldWriter)
        requires self.writer_matches(),
        ensures have.id() == self.key().writer, have@ == self.fields(),
    {
        &self.writer
    }

    pub(in crate::pool::banked_lifo) proof fn update_writer(
        tracked &mut self, tracked authority: &mut GhostVarAuth<FieldState>, state: FieldState,
    )
        requires
            old(self).writer_matches(), old(authority).id() == old(self).key().writer,
            state.epoch == old(self).fields().epoch,
        ensures
            final(self).binding() == old(self).binding(),
            final(self).writer_matches(),
            final(self).registered() == old(self).registered(),
            final(self).fields() == state,
            final(self).epoch() == old(self).epoch(),
            final(self).epoch_identity() == old(self).epoch_identity(),
            final(self).epoch_charge() == old(self).epoch_charge(),
            final(self).inline_charge() == old(self).inline_charge(),
            final(authority).id() == old(authority).id(),
            final(authority)@ == state,
    {
        authority.update(&mut self.writer, state);
    }

    pub(in crate::pool::banked_lifo) proof fn for_return(
        tracked self, ids: &FreeIds, id: usize, view: ThreadView, tracked zero: ZeroReferenceCount,
        tracked retired: Option<EpochRetirement>,
    ) -> (tracked result: (IdLease, VacantRecord))
        requires self.matches(ids, id), self.writer_matches(), self.fields().seen(view),
            !self.key().is_epoch, zero.ready_at(self.key().refs, view), self.can_return_epoch(retired),
        ensures
            ids.owns(id, result.0), result.1.ready_at(ids.keys()[id as nat], view),
    {
        let tracked charge;
        if retired.is_some() {
            let tracked value = retired.tracked_unwrap();
            charge = value.into_charge();
        } else {
            charge = self.inline_charge.tracked_unwrap();
        }
        (self.token, VacantRecord { zero, writer: self.writer, charge: Some(charge) })
    }
}

pub ghost struct RefUnit {
    pub birth: nat,
    pub view: ThreadView,
}

pub open spec fn units(unit: RefUnit, n: nat) -> Multiset<RefUnit>
    decreases n,
{
    if n == 0 { Multiset::empty() } else { units(unit, (n - 1) as nat).insert(unit) }
}

pub(in crate::pool::banked_lifo) proof fn units_weight(unit: RefUnit, n: nat)
    ensures
        units(unit, n).len() == n,
        forall|key: RefUnit| #[trigger] units(unit, n).count(key)
            == if key == unit { n } else { 0 },
    decreases n,
{
    if n != 0 {
        units_weight(unit, (n - 1) as nat);
        assert(units(unit, n) == units(unit, (n - 1) as nat).insert(unit));
    }
}

pub(in crate::pool::banked_lifo) open spec fn view_covers(units: Multiset<RefUnit>, birth: nat, view: ThreadView) -> bool {
    forall|unit: RefUnit| #[trigger] units.count(unit) > 0 ==> unit.birth == birth && view.contains(unit.view)
}

pub(in crate::pool::banked_lifo) open spec fn debt_covered(
    debt: FieldStamp<u64>, available: Multiset<RefUnit>, view: ThreadView,
) -> bool {
    debt.seen(view) || exists|unit: RefUnit| #[trigger] available.count(unit) > 0 && debt.seen(unit.view)
}

pub(in crate::pool::banked_lifo) proof fn preserve_debt_cover(
    debt: FieldStamp<u64>, available: Multiset<RefUnit>, next: Multiset<RefUnit>,
    before: ThreadView, after: ThreadView,
)
    requires debt_covered(debt, available, before), available.subset_of(next), after.contains(before),
    ensures debt_covered(debt, next, after),
{
    if debt.seen(before) {
        debt.forward(before, after);
    } else {
        let unit = choose|unit: RefUnit| available.count(unit) > 0 && #[trigger] debt.seen(unit.view);
        assert(next.count(unit) > 0);
    }
}

pub(in crate::pool::banked_lifo) proof fn release_debt_cover(
    debt: FieldStamp<u64>, available: Multiset<RefUnit>, removed: Multiset<RefUnit>,
    before: ThreadView, held: ThreadView, after: ThreadView, birth: nat,
)
    requires
        debt_covered(debt, available, before),
        view_covers(removed, birth, held),
        removed.subset_of(available),
        after.contains(held), after.contains(before),
    ensures debt_covered(debt, available.sub(removed), after),
{
    if debt.seen(before) {
        debt.forward(before, after);
    } else {
        let unit = choose|unit: RefUnit| available.count(unit) > 0 && #[trigger] debt.seen(unit.view);
        if removed.count(unit) > 0 {
            debt.forward(unit.view, held);
            debt.forward(held, after);
        } else {
            assert(available.sub(removed).count(unit) > 0);
        }
    }
}

proof fn independent_bundle(old: Multiset<RefUnit>, taken: Multiset<RefUnit>, birth: nat)
    requires
        taken.subset_of(old),
        forall|unit: RefUnit| #[trigger] old.count(unit) > 0 ==> unit.birth == birth,
    ensures
        taken.len() <= old.len(),
        forall|unit: RefUnit| #[trigger] taken.count(unit) > 0 ==> unit.birth == birth,
{
    assert(taken.add(old.sub(taken)) =~= old);
}

} // verus!

tokenized_state_machine! {
    ref_model {
        fields {
            #[sharding(constant)]
            pub debt_source: InstanceId,
            #[sharding(variable)]
            pub state: RefState,
            #[sharding(option)]
            pub zero: Option<(nat, ThreadView)>,
            #[sharding(multiset)]
            pub refs: Multiset<RefUnit>,
            #[sharding(storage_option)]
            pub stored_lease: Option<RecordLease>,
            #[sharding(persistent_map)]
            pub publications: Map<nat, RecordPublication>,
            #[sharding(map)]
            pub root_candidates: Map<nat, RecordPublication>,
            #[sharding(map)]
            pub debt_drafts: Map<nat, RecordPublication>,
            #[sharding(storage_map)]
            pub consumed: Map<nat, debt_calls::issued>,
            #[sharding(persistent_map)]
            pub exchanges: Map<nat, DebtResult>,
        }

        #[invariant]
        pub fn live_lease(&self) -> bool {
            &&& self.stored_lease == self.state.lease
            &&& !(self.state.lease.is_some() && self.state.taking_debt.is_some())
            &&& (self.state.lease.is_some() || self.state.taking_debt.is_some()) == (self.state.count > 0)
        }

        #[invariant]
        pub fn publication_history(&self) -> bool {
            let birth = self.state.region.first;
            &&& forall|at: nat| #[trigger] self.publications.dom().contains(at) ==> at <= birth
            &&& self.state.publication.is_some() == (self.state.count > 0)
            &&& self.state.publication.is_some() ==> {
                let current = self.state.publication.unwrap();
                &&& self.publications.dom().contains(birth)
                &&& self.publications[birth] == current
                &&& self.state.lease.is_some() ==> {
                    let lease = self.state.lease.unwrap();
                    &&& lease.binding() == current.binding && lease.epoch_identity() == current.epoch
                }
                &&& self.state.taking_debt.is_some() ==> {
                    let checkout = self.state.taking_debt.unwrap();
                    &&& checkout.binding == current.binding && checkout.epoch_identity == current.epoch
                }
                &&& current.view == self.state.start_view
            }
        }

        #[invariant]
        pub fn root_candidates_are_publications(&self) -> bool {
            &&& forall|at: nat| #[trigger] self.root_candidates.dom().contains(at) ==>
                self.publications.dom().contains(at) && self.root_candidates[at] == self.publications[at]
            &&& forall|at: nat| #[trigger] self.debt_drafts.dom().contains(at) ==>
                self.publications.dom().contains(at) && self.debt_drafts[at] == self.publications[at]
        }

        #[invariant]
        pub fn consumed_calls(&self) -> bool {
            &&& self.consumed == self.state.attempts
            &&& forall|id: nat| #[trigger] self.consumed.dom().contains(id) ==> {
                &&& self.consumed[id].instance_id() == self.debt_source
                &&& self.consumed[id].key() == id
            }
            &&& self.exchanges.dom().subset_of(self.state.attempts.dom())
            &&& self.state.taking_debt.is_some() ==> {
                let call = self.state.taking_debt.unwrap().call;
                &&& self.state.attempts.dom().contains(call)
                &&& !self.exchanges.dom().contains(call)
            }
        }

        #[invariant]
        pub fn debt_paid(&self) -> bool {
            forall|call: nat| #[trigger] self.exchanges.dom().contains(call) ==> {
                let result = self.exchanges[call];
                &&& result.birth <= self.state.region.first
                &&& result.birth == self.state.region.first && result.value != NO_DEBT as u64 ==> {
                    &&& self.state.publication.is_some()
                    &&& result.record == self.state.publication.unwrap().binding.key
                    &&& self.state.lease.is_some() ==> {
                        let fields = self.state.lease.unwrap().fields();
                        fields.debt.last > fields.first_debt
                    }
                    &&& self.state.taking_debt.is_some() ==> {
                        let fields = self.state.taking_debt.unwrap().fields;
                        fields.debt.last > fields.first_debt
                    }
                }
            }
        }

        #[invariant]
        pub fn count_refs(&self) -> bool {
            &&& self.state.count == self.refs.len()
            &&& self.state.units == self.refs
        }

        #[invariant]
        pub fn only_current_refs(&self) -> bool {
            forall|unit: RefUnit| #[trigger] self.refs.count(unit) > 0
                ==> unit.birth == self.state.region.first
        }

        #[invariant]
        pub fn zero_ownership(&self) -> bool {
            &&& self.zero.is_some() == (self.state.count == 0)
            &&& self.zero.is_some() ==> self.zero.unwrap() == (self.state.region.first, self.state.start_view)
        }

        init! {
            start(first: nat, view: ThreadView, debt_source: InstanceId) {
                init debt_source = debt_source;
                init state = RefState { region: RefRegion { first, last: first }, count: 0, start_view: view, lease: None, publication: None, units: Multiset::empty(), taking_debt: None, attempts: Map::empty() };
                init zero = Some((first, view));
                init refs = Multiset::empty();
                init stored_lease = None;
                init publications = Map::empty();
                init root_candidates = Map::empty();
                init debt_drafts = Map::empty();
                init consumed = Map::empty();
                init exchanges = Map::empty();
            }
        }

        transition! {
            publish(previous: (nat, ThreadView), at: nat, count: nat, message: ThreadView, lease: RecordLease) {
                require(count != 0 && at > pre.state.region.first);
                remove zero -= Some(previous);
                let introduced = units(RefUnit { birth: at, view: message }, count);
                add refs += (introduced);
                deposit stored_lease += Some(lease);
                let made = lease.publication(message);
                add publications (union)= [at => made];
                add root_candidates += [at => made];
                add debt_drafts += [at => made];
                update state = RefState {
                    region: RefRegion { first: at, last: at }, count, start_view: message,
                    lease: Some(lease), publication: Some(made), units: introduced, taking_debt: None, attempts: pre.state.attempts,
                };
            }
        }

        transition! {
            sample(region: RefRegion) {
                require(region.first == pre.state.region.first);
                update state = RefState { region, ..pre.state };
            }
        }

        transition! {
            take(region: RefRegion) {
                require(pre.state.count != 0 && region.first == pre.state.region.first);
                let unit = RefUnit { birth: region.first, view: pre.state.start_view };
                add refs += { unit };
                add publications (union)= [region.first => pre.state.publication.unwrap()];
                update state = RefState { region, count: pre.state.count + 1, units: pre.state.units.insert(unit), ..pre.state };
            }
        }

        transition! {
            release_some(held: Multiset<RefUnit>, region: RefRegion) {
                require(0 < held.len() < pre.state.count);
                require(region.first == pre.state.region.first);
                remove refs -= (held);
                update state = RefState {
                    region, count: (pre.state.count - held.len()) as nat, units: pre.state.units.sub(held), ..pre.state
                };
            }
        }

        transition! {
            release_last(held: Multiset<RefUnit>, region: RefRegion, message: ThreadView) {
                require(0 < held.len() == pre.state.count && region.first > pre.state.region.first && pre.state.lease.is_some());
                remove refs -= (held);
                add zero += Some((region.first, message));
                withdraw stored_lease -= Some(pre.state.lease.unwrap());
                update state = RefState {
                    region, count: 0, start_view: message, lease: None, publication: None,
                    units: Multiset::empty(), taking_debt: None, attempts: pre.state.attempts,
                };
            }
        }

        property! {
            zero_owner(receipt: (nat, ThreadView)) {
                have zero >= Some(receipt);
                assert(pre.state.count == 0);
                assert(receipt == (pre.state.region.first, pre.state.start_view));
            }
        }

        transition! {
            begin_debt(attempt: debt_calls::issued) {
                require(pre.state.lease.is_some());
                require(attempt.instance_id() == pre.debt_source);
                let lease = pre.state.lease.unwrap();
                let key = attempt.key();
                require(!pre.state.attempts.dom().contains(key));
                require(attempt.value().record == lease.binding().key);
                require(attempt.value().birth == pre.state.region.first);
                withdraw stored_lease -= Some(lease);
                // Keep consumed rights for the lifetime of the record.
                deposit consumed += [key => attempt];
                let checkout = DebtCheckout { binding: lease.binding(), fields: lease.fields(), epoch: lease.epoch(), epoch_identity: lease.epoch_identity(), inline_charge: lease.inline_charge(), call: key };
                update state = RefState {
                    lease: None, taking_debt: Some(checkout),
                    attempts: pre.state.attempts.insert(key, attempt), ..pre.state
                };
            }
        }

        transition! {
            finish_debt(lease: RecordLease, taken: RefUnit, seen: ThreadView, result: DebtResult) {
                require(pre.state.taking_debt.is_some());
                let checkout = pre.state.taking_debt.unwrap();
                require(checkout.binding == lease.binding() && checkout.epoch == lease.epoch());
                require(checkout.epoch_identity == lease.epoch_identity());
                require(checkout.inline_charge == lease.inline_charge());
                require(result.record == checkout.binding.key && result.birth == pre.state.region.first);
                require(result.event.success_order == Ordering::AcqRel && result.event.failure_order.is_none() && result.event.weak.is_none());
                require(lease.fields().first_debt == checkout.fields.first_debt);
                require(result.value != NO_DEBT as u64 ==> result.event.load_timestamp == checkout.fields.first_debt);
                let debt = checkout.fields.debt;
                let replacement_debt = lease.fields().debt;
                require(debt.last == result.event.load_timestamp);
                require(debt.point.hist().contains_timestamp(debt.last));
                require(debt.point.hist().value(debt.last) == result.value);
                require(replacement_debt.point.loc() == debt.point.loc());
                require(replacement_debt.last == debt.last + 1);
                require(store_insert_history(debt.point, replacement_debt.point, NO_DEBT as u64,
                    replacement_debt.last, result.event.store_message_view));
                require(replacement_debt.point.hist().contains_timestamp(replacement_debt.last));
                require(replacement_debt.point.hist().value(replacement_debt.last) == NO_DEBT as u64);
                require(replacement_debt.point.hist().thread_view(replacement_debt.last) == result.event.store_message_view);
                remove refs -= { taken };
                let replacement = RefUnit { birth: pre.state.region.first, view: seen };
                add refs += { replacement };
                deposit stored_lease += Some(lease);
                add exchanges (union)= [checkout.call => result];
                update state = RefState {
                    lease: Some(lease), taking_debt: None, units: pre.state.units.remove(taken).insert(replacement),
                    ..pre.state
                };
            }
        }

        property! {
            predecessor_paid(call: nat, result: DebtResult) {
                have exchanges >= [call => result];
                require(pre.state.taking_debt.is_some());
                require(result.birth == pre.state.region.first && result.value != NO_DEBT as u64);
                let fields = pre.state.taking_debt.unwrap().fields;
                assert(fields.debt.last > fields.first_debt);
            }
        }

        property! {
            used_debt(call: nat, saved: debt_calls::issued) {
                require(pre.state.attempts.dom().contains(call));
                require(pre.state.attempts[call] == saved);
                assert(saved.instance_id() == pre.debt_source && saved.key() == call);
                guard consumed >= [call => saved];
            }
        }

        #[inductive(begin_debt)]
        fn begin_debt_inductive(pre: Self, post: Self, attempt: debt_calls::issued) {}

        #[inductive(finish_debt)]
        fn finish_debt_inductive(pre: Self, post: Self, lease: RecordLease, taken: RefUnit, seen: ThreadView, result: DebtResult) {}

        property! {
            current_publication(at: nat, publication: RecordPublication) {
                have publications >= [at => publication];
                require(pre.state.count > 0 && at == pre.state.region.first);
                assert(pre.state.publication == Some(publication));
                assert(pre.state.lease.is_some() ==> pre.state.lease.unwrap().binding() == publication.binding);
                assert(pre.state.start_view == publication.view);
            }
        }

        property! {
            guard_record(lease: RecordLease) {
                require(pre.state.lease == Some(lease));
                guard stored_lease >= Some(lease);
            }
        }

        property! {
            live_refs(held: Multiset<RefUnit>, generation: nat) {
                have refs >= (held);
                require(held.len() > 0 && held.choose().birth == generation);
                assert(held.subset_of(pre.state.units));
                assert(pre.state.region.first == generation && held.len() <= pre.state.count) by {
                    independent_bundle(pre.refs, held, pre.state.region.first);
                    assert(held.count(held.choose()) > 0);
                };
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, first: nat, view: ThreadView, debt_source: InstanceId) {}

        #[inductive(publish)]
        fn publish_inductive(
            pre: Self, post: Self, previous: (nat, ThreadView), at: nat, count: nat, message: ThreadView, lease: RecordLease,
        ) {
            units_weight(RefUnit { birth: at, view: message }, count);
            assert(pre.refs.len() == 0);
            assert(!pre.publications.dom().contains(at));
            assert(!pre.root_candidates.dom().contains(at));
            lemma_multiset_empty_len(pre.refs);
            assert(post.refs =~= units(RefUnit { birth: at, view: message }, count));
        }

        #[inductive(sample)]
        fn sample_inductive(pre: Self, post: Self, region: RefRegion) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, region: RefRegion) {}

        #[inductive(release_some)]
        fn release_some_inductive(pre: Self, post: Self, held: Multiset<RefUnit>, region: RefRegion) {}

        #[inductive(release_last)]
        fn release_last_inductive(pre: Self, post: Self, held: Multiset<RefUnit>, region: RefRegion, message: ThreadView) {
            assert(post.refs.len() == 0);
            lemma_multiset_empty_len(post.refs);
        }
    }
}

verus! {

pub tracked struct ZeroReferenceCount {
    pub(in crate::pool::banked_lifo) tracked receipt: ref_model::zero,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
}

impl ZeroReferenceCount {
    pub(in crate::pool::banked_lifo) open spec fn ready(self, cell: &ReferenceCount, view: ThreadView) -> bool {
        self.ready_at((cell.loc(), cell.id()), view)
    }

    pub(in crate::pool::banked_lifo) open spec fn ready_at(self, identity: (CellId, InstanceId), view: ThreadView) -> bool {
        &&& self.receipt.instance_id() == identity.1
        &&& self.point.loc() == identity.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.receipt.value().0
        &&& view.contains(self.receipt.value().1)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, identity: (CellId, InstanceId), before: ThreadView, after: ThreadView)
        requires self.ready_at(identity, before), after.contains(before),
        ensures self.ready_at(identity, after),
    {
        self.point.get_timestamp_monotonic(after, before);
    }
}

pub(in crate::pool::banked_lifo) type RootPublication = ref_model::root_candidates;
pub(in crate::pool::banked_lifo) type DebtDraft = ref_model::debt_drafts;

pub(in crate::pool::banked_lifo) open spec fn root_publication(
    candidate: RootPublication, units: ReferenceUnits,
) -> bool {
    &&& candidate.instance_id() == units.publication.instance_id()
    &&& candidate.key() == units.birth
    &&& candidate.value() == units.publication.value()
}

pub tracked struct ReferenceUnits {
    pub(in crate::pool::banked_lifo) tracked token: ref_model::refs_multiset,
    pub(in crate::pool::banked_lifo) tracked publication: ref_model::publications,
    pub(in crate::pool::banked_lifo) tracked registry: IdStart::ready,
    pub(in crate::pool::banked_lifo) ghost birth: nat,
    pub(in crate::pool::banked_lifo) ghost publication_view: ThreadView,
    pub(in crate::pool::banked_lifo) ghost point: AtomicPointsTo<u64>,
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) open spec fn acquired(self, cell: &ReferenceCount, view: ThreadView, count: u64) -> bool {
        &&& self.acquired_for(cell.key(), view, count)
        &&& cell.key().refs == (cell.loc(), cell.id())
        &&& self.publication.value().backed_by(cell.backing_id())
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired_for(self, key: MetadataKey, view: ThreadView, count: u64) -> bool {
        &&& self.token.instance_id() == key.refs.1
        &&& self.publication.instance_id() == key.refs.1
        &&& self.publication.key() == self.birth
        &&& self.publication.value().view == self.publication_view
        &&& self.publication.value().binding.key == key
        &&& self.publication.value().binding.registered_by(self.registry)
        &&& {
            let published = self.publication.value();
            published.fields.epoch.point.hist().value(published.fields.epoch.last) == published.epoch.index() as u64
        }
        &&& view_covers(self.token.multiset(), self.birth, view)
        &&& self.token.multiset().len() == count
        &&& count > 0
        &&& self.point.loc() == key.refs.0
        &&& self.point.get_timestamp(view).is_some()
        &&& self.point.get_timestamp(view).unwrap() >= self.birth
        &&& self.point.hist().contains_timestamp(self.birth)
        &&& self.point.hist().thread_view(self.birth) == self.publication_view
        &&& view.contains(self.publication_view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, cell: &ReferenceCount, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired(cell, before, count), after.contains(before),
        ensures self.acquired(cell, after, count),
    {
        self.forward_for(cell.key(), before, after, count);
    }

    pub(in crate::pool::banked_lifo) proof fn forward_for(
        &self, key: MetadataKey, before: ThreadView, after: ThreadView, count: u64,
    )
        requires self.acquired_for(key, before, count), after.contains(before),
        ensures self.acquired_for(key, after, count),
    {
        self.point.get_timestamp_monotonic(after, before);
        assert forall|unit: RefUnit| #[trigger] self.token.multiset().count(unit) > 0 implies
            unit.birth == self.birth && after.contains(unit.view) by {}
    }
}

proof fn move_units(
    tracked source: &mut ref_model::refs_multiset,
    tracked target: &mut ref_model::refs_multiset,
    count: nat,
)
    requires
        old(source).instance_id() == old(target).instance_id(),
        old(source).multiset().len() >= count,
    ensures
        final(source).instance_id() == old(source).instance_id(),
        final(target).instance_id() == old(target).instance_id(),
        final(source).multiset().len() + count == old(source).multiset().len(),
        final(target).multiset().len() == old(target).multiset().len() + count,
        final(source).multiset().add(final(target).multiset()) == old(source).multiset().add(old(target).multiset()),
    decreases count,
{
    if count > 0 {
        let unit = source.multiset().choose();
        let tracked one = source.remove(unit);
        target.insert(one);
        move_units(source, target, (count - 1) as nat);
        assert(final(source).multiset().add(final(target).multiset()) =~= old(source).multiset().add(old(target).multiset()));
    }
}

proof fn keep_coverage(
    left: Multiset<RefUnit>, right: Multiset<RefUnit>, have: Multiset<RefUnit>, birth: nat, view: ThreadView,
)
    requires
        have.subset_of(left.add(right)),
        view_covers(left, birth, view), view_covers(right, birth, view),
    ensures view_covers(have, birth, view),
{
    assert forall|unit: RefUnit| #[trigger] have.count(unit) > 0 implies
        unit.birth == birth && view.contains(unit.view) by {
        assert(left.add(right).count(unit) > 0);
        assert(left.count(unit) > 0 || right.count(unit) > 0);
    }
}

impl ReferenceUnits {
    pub(in crate::pool::banked_lifo) proof fn split(
        tracked &mut self, cell: &ReferenceCount, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired(cell, view, total), 0 < moved < total,
        ensures final(self).acquired(cell, view, (total - moved) as u64),
            part.acquired(cell, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
            final(self).publication == old(self).publication, part.publication == old(self).publication,
    {
        self.split_for(cell.key(), view, total, moved)
    }

    pub(in crate::pool::banked_lifo) proof fn split_for(
        tracked &mut self, key: MetadataKey, view: ThreadView, total: u64, moved: u64,
    ) -> (tracked part: Self)
        requires old(self).acquired_for(key, view, total), 0 < moved < total,
        ensures final(self).acquired_for(key, view, (total - moved) as u64),
            part.acquired_for(key, view, moved),
            final(self).birth == old(self).birth, part.birth == old(self).birth,
            final(self).publication == old(self).publication, part.publication == old(self).publication,
    {
        let birth = self.birth;
        let old_units = self.token.multiset();
        let tracked mut token = ref_model::refs_multiset::empty(key.refs.1);
        move_units(&mut self.token, &mut token, moved as nat);
        assert(self.token.multiset().add(token.multiset()) =~= old_units);
        keep_coverage(old_units, Multiset::empty(), token.multiset(), birth, view);
        keep_coverage(old_units, Multiset::empty(), self.token.multiset(), birth, view);
        Self { token, publication: self.publication.clone(), registry: self.registry.clone(), birth, publication_view: self.publication_view, point: self.point }
    }

    pub(in crate::pool::banked_lifo) proof fn join(
        tracked &mut self, tracked other: Self, cell: &ReferenceCount, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired(cell, view, left), other.acquired(cell, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired(cell, view, (left + right) as u64),
            final(self).birth == old(self).birth, final(self).publication == old(self).publication,
    {
        self.join_for(other, cell.key(), view, left, right);
    }

    pub(in crate::pool::banked_lifo) proof fn join_for(
        tracked &mut self, tracked other: Self, key: MetadataKey, view: ThreadView, left: u64, right: u64,
    )
        requires old(self).acquired_for(key, view, left), other.acquired_for(key, view, right),
            old(self).birth == other.birth, left + right <= u64::MAX,
        ensures final(self).acquired_for(key, view, (left + right) as u64),
            final(self).birth == old(self).birth, final(self).publication == old(self).publication,
    {
        let birth = self.birth;
        let earlier = self.token.multiset();
        let incoming = other.token.multiset();
        let tracked mut source = other.token;
        move_units(&mut source, &mut self.token, right as nat);
        assert(source.multiset().len() == 0);
        lemma_multiset_empty_len(source.multiset());
        assert(source.multiset() == Multiset::empty());
        assert(self.token.multiset() =~= incoming.add(earlier));
        assert(incoming.add(earlier) =~= earlier.add(incoming));
        keep_coverage(earlier, incoming, self.token.multiset(), birth, view);
    }
}

} // verus!
