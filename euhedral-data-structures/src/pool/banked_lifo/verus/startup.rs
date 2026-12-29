// verus: proven
//! Initial ownership of the allocated link and metadata directories.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::encoding::FIRST_EPOCH;
use super::super::link::initial_links;
use super::super::tagged::census::CensusSource;
use super::super::trusted::epoch_charges::{ChargePred, DirectCharges, epoch_charges};
use super::super::trusted::{ActorPhase, IdStart, LinkOwner, SlotActorCatalog, SlotActorPermits};
use super::super::{BankedLifo, LifoHead};
use super::super::{epoch, record};
use super::epoch_refs::{EpochIdentity, EpochLease, EpochStartPublication};
use super::id_model::IdLease;
use super::inventory::{SweepResult, WordObservation, bitmap_inventory};
use super::metadata::{MetadataKey, VacantEpoch, record_inventory_namespace};
use super::pending::PendingEpoch;
use super::record_fields::VacantRecord;
use super::slot_actors::{DirectRight, RawActorRight, SlotActor, SuspendedPin};
use super::slot_actors::{RosterAccess, RosterInvariant, RosterStartup, fresh_permits};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;

verus! {

pub(in crate::pool) open spec fn backing_namespace(
    records: (int, int, int, int), epochs: (int, int, int),
) -> int {
    let epoch_max = if epochs.0 > epochs.1 { epochs.0 } else { epochs.1 };
    let record_max = if records.1 > records.3 { records.1 } else { records.3 };
    1 + if record_max > epoch_max { record_max } else { epoch_max }
}

pub(in crate::pool) open spec fn epoch_inventory_namespace(
    records: (int, int, int, int), epochs: (int, int, int),
) -> int {
    let backing = backing_namespace(records, epochs);
    1 + if epochs.2 > backing { epochs.2 } else { backing }
}

impl BankedLifo {
    pub(in crate::pool) closed spec fn record_inventory_namespace(&self) -> int {
        self.free_records.inventory_namespace()
    }

    pub(in crate::pool) closed spec fn epoch_inventory_namespace(&self) -> int {
        self.free_epochs.inventory_namespace()
    }
}

impl LifoHead {
    pub(in crate::pool) open spec fn record_operations_ready(&self, lifo: &BankedLifo, ready: BankedReady) -> bool {
        let head = self.cohort_namespace();
        let counters = ready.record_registration().1.1;
        let inventory = lifo.record_inventory_namespace();
        let backing = lifo.backing_namespace();
        let debt = lifo.debt_namespace();
        &&& lifo.record_storage_started(ready)
        &&& counters != head && counters != inventory
        &&& ready.epoch_registration().1.0 != head && ready.epoch_registration().1.1 != head
        &&& self.inline_namespaces().0 != head && self.inline_namespaces().1 != head
        &&& counters != ready.epoch_registration().1.1
        &&& ready.record_registration().1.0 != backing && ready.record_registration().1.2 != backing
        &&& debt != ready.record_registration().1.0 && debt != counters
        &&& inventory != head && inventory != backing
        &&& backing != head && debt != backing && debt != head
    }

    pub(in crate::pool) open spec fn census_ready(&self, lifo: &BankedLifo, roster: RosterInvariant) -> bool {
        let head = self.cohort_namespace();
        let records = lifo.record_inventory_namespace();
        let epochs = lifo.epoch_inventory_namespace();
        let actors = roster.namespace();
        &&& roster.constant() == (lifo.slot_actor_id(), lifo.capacity())
        &&& epochs != records && epochs != head && epochs != lifo.backing_namespace()
        &&& actors != head && actors != records && actors != epochs
        &&& actors != lifo.debt_namespace() && actors != lifo.backing_namespace()
    }

    pub(in crate::pool::banked_lifo) proof fn project_record_operations(&self, lifo: &BankedLifo, ready: BankedReady)
        requires self.record_operations_ready(lifo, ready),
        ensures
            lifo.record_storage_started(ready),
            lifo.free_records.inventory_namespace() != self.fast.tagged.namespace(),
            lifo.free_records.inventory_namespace() != lifo.backing_namespace(),
            lifo.backing_namespace() != self.fast.tagged.namespace(),
            lifo.debt_namespace() != self.fast.tagged.namespace(),
            ready.record_registration().1.1 != self.fast.tagged.namespace(),
            ready.record_registration().1.1 != lifo.free_records.inventory_namespace(),
    {
        self.project_cohort_namespace();
    }
}

pub(in crate::pool) tracked struct BankedInitial {
    pub(in crate::pool::banked_lifo) tracked head_start: RosterStartup,
    pub(in crate::pool::banked_lifo) tracked actors: SlotActorPermits,
    pub(in crate::pool::banked_lifo) tracked owners: Map<nat, LinkOwner>,
    pub(in crate::pool::banked_lifo) tracked charges: epoch_charges::slots_set,
    pub(in crate::pool::banked_lifo) tracked record_start: IdStart::unstarted,
    pub(in crate::pool::banked_lifo) tracked epoch_start: IdStart::unstarted,
}

pub(in crate::pool) tracked struct BankedReady {
    tracked head_start: Option<RosterStartup>,
    tracked actors: Option<SlotActorPermits>,
    pub(in crate::pool::banked_lifo) tracked records: IdStart::ready,
    pub(in crate::pool::banked_lifo) tracked epochs: IdStart::ready,
    tracked charges: DirectCharges,
    ghost epoch_ns: (int, int),
    ghost record_ns: (int, int, int),
}

impl BankedInitial {
    pub(in crate::pool) closed spec fn owners(self) -> Map<nat, LinkOwner> { self.owners }
}

impl BankedReady {
    pub(in crate::pool) closed spec fn record_registration(self) -> (IdStart::ready, (int, int, int)) {
        (self.records, self.record_ns)
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_records(tracked &self) -> (tracked records: &IdStart::ready)
        ensures *records == self.record_registration().0,
    {
        &self.records
    }

    pub(in crate::pool) closed spec fn epoch_registration(self) -> (IdStart::ready, (int, int)) {
        (self.epochs, self.epoch_ns)
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_epochs(tracked &self) -> (tracked epochs: &IdStart::ready)
        ensures *epochs == self.epoch_registration().0,
    {
        &self.epochs
    }

    pub(in crate::pool::banked_lifo) closed spec fn charge_namespace(self) -> int { self.charges.namespace() }

    pub(in crate::pool) closed spec fn direct_charge_range(self) -> Set<int> {
        let n = self.charges.constant().2 as int;
        Set::range(2 * n, 3 * n)
    }
}

impl BankedLifo {
    pub(in crate::pool) closed spec fn slot_actor_id(&self) -> InstanceId {
        self.slot_actors@.id()
    }

    pub(in crate::pool) closed spec fn slot_actor_capacity(&self) -> u32 {
        self.slot_actors@.capacity()
    }

    pub(in crate::pool) closed spec fn slot_head_count(&self) -> nat {
        self.slot_actors@.head_count()
    }

    pub(in crate::pool) closed spec fn has_head_startup(&self, ready: BankedReady) -> bool {
        ready.head_start.is_some() && self.fresh_head_start(ready.head_start.unwrap())
    }

    pub(in crate::pool::banked_lifo) open spec fn fresh_head_start(&self, startup: RosterStartup) -> bool {
        &&& startup.catalog() == self.slot_actor_id()
        &&& startup.unbound()
        &&& startup.pending() == Set::<nat>::range(0, self.slot_head_count())
        &&& startup.parked().is_empty()
        &&& startup.access_state().valid() && startup.access_state().private()
        &&& startup.access_state().id() == self.slot_actor_id()
        &&& startup.access_state().head_count() == self.slot_head_count()
        &&& forall|ordinal: nat| ordinal < self.slot_head_count() ==> #[trigger] startup.access_state().count(ordinal) == 0
    }

    pub(in crate::pool) proof fn activate_actor_census(
        tracked &self, tracked startup: RosterStartup, namespace: int,
    ) -> (tracked authority: RosterInvariant)
        requires startup.unbound(), startup.catalog() == self.slot_actor_id(), startup.pending().is_empty(),
        ensures
            authority.constant() == (self.slot_actor_id(), self.slot_actor_capacity()),
            authority.namespace() == namespace,
    {
        let tracked (authority, _access) = startup.finalize(self.slot_actors.borrow().clone(), namespace);
        authority
    }

    pub(in crate::pool) proof fn activate_actor_census_with_access(
        tracked &self, tracked startup: RosterStartup, namespace: int,
    ) -> (tracked authority: (RosterInvariant, RosterAccess))
        requires startup.unbound(), startup.catalog() == self.slot_actor_id(), startup.pending().is_empty(),
        ensures
            authority.0.constant() == (self.slot_actor_id(), self.slot_actor_capacity()),
            authority.0.namespace() == namespace,
            authority.1 == startup.access_state(),
    {
        startup.finalize(self.slot_actors.borrow().clone(), namespace)
    }

    pub(in crate::pool) proof fn take_head_startup(&self, tracked ready: &mut BankedReady)
        -> (tracked startup: RosterStartup)
        requires self.has_head_startup(*old(ready)),
        ensures
            startup.catalog() == self.slot_actor_id(), startup.unbound(),
            startup.pending() == Set::<nat>::range(0, self.slot_head_count()),
            startup.access_state().valid(), startup.access_state().private(),
            startup.access_state().id() == self.slot_actor_id(),
            startup.access_state().head_count() == self.slot_head_count(),
            forall|ordinal: nat| ordinal < self.slot_head_count() ==> #[trigger] startup.access_state().count(ordinal) == 0,
            !self.has_head_startup(*final(ready)),
            final(ready).record_registration() == old(ready).record_registration(),
            final(ready).epoch_registration() == old(ready).epoch_registration(),
            final(ready).direct_charge_range() == old(ready).direct_charge_range(),
            self.storage_ready(*old(ready)) ==> self.storage_ready(*final(ready)),
            self.record_storage_started(*old(ready)) ==> self.record_storage_started(*final(ready)),
            self.epoch_storage_started(*old(ready)) ==> self.epoch_storage_started(*final(ready)),
            self.has_initial_slot_actors(*final(ready)) == self.has_initial_slot_actors(*old(ready)),
    {
        ready.head_start.tracked_take()
    }

    pub(in crate::pool) open spec fn fresh_slot_actors(&self, permits: SlotActorPermits) -> bool {
        let domain = Set::<nat>::range(0, self.capacity() as nat);
        &&& self.slot_actor_capacity() == self.capacity()
        &&& permits.0.instance_id() == self.slot_actor_id()
        &&& permits.1.instance_id() == self.slot_actor_id()
        &&& permits.0.map().dom() == domain
        &&& permits.1.map().dom() == domain
        &&& forall|i: nat| #[trigger] permits.0.map().dom().contains(i) ==>
            permits.0.map()[i] == ActorPhase::Outside(i as u32)
        &&& forall|i: nat| #[trigger] permits.1.map().dom().contains(i) ==>
            permits.1.map()[i].is_none()
    }

    pub(in crate::pool::banked_lifo) proof fn confirm_fresh_slot_actors(
        &self, permits: SlotActorPermits, capacity: u32,
    )
        requires
            self.capacity() == capacity, self.slot_actors@.capacity() == capacity,
            permits.0.instance_id() == self.slot_actors@.id(),
            permits.1.instance_id() == self.slot_actors@.id(),
            permits.0.map() == Map::new(Set::<nat>::range(0, capacity as nat),
                |id: nat| ActorPhase::Outside(id as u32)),
            permits.1.map() == Map::new(Set::<nat>::range(0, capacity as nat),
                |_: nat| None),
        ensures self.fresh_slot_actors(permits),
    {}

    pub(in crate::pool::banked_lifo) proof fn project_fresh_permits(&self, permits: SlotActorPermits)
        requires self.fresh_slot_actors(permits),
        ensures fresh_permits(self.slot_actors@, permits),
    {}

    pub(in crate::pool::banked_lifo) proof fn project_slot_head_count(&self)
        ensures self.slot_head_count() == self.slot_actors@.head_count(),
    {}

    pub(in crate::pool) closed spec fn has_initial_slot_actors(&self, ready: BankedReady) -> bool {
        ready.actors.is_some() && self.fresh_slot_actors(ready.actors.unwrap())
    }

    pub(in crate::pool) proof fn slot_actor_catalog(tracked &self) -> (tracked catalog: &SlotActorCatalog)
        ensures catalog.id() == self.slot_actor_id(), catalog.capacity() == self.slot_actor_capacity(),
            catalog.head_count() == self.slot_head_count(),
    {
        self.slot_actors.borrow()
    }

    pub(in crate::pool) proof fn take_slot_actors(
        &self, tracked ready: &mut BankedReady,
    ) -> (tracked permits: SlotActorPermits)
        requires self.has_initial_slot_actors(*old(ready)),
        ensures
            self.fresh_slot_actors(permits),
            !self.has_initial_slot_actors(*final(ready)),
            self.has_head_startup(*old(ready)) ==> self.has_head_startup(*final(ready)),
            final(ready).record_registration() == old(ready).record_registration(),
            final(ready).epoch_registration() == old(ready).epoch_registration(),
            final(ready).direct_charge_range() == old(ready).direct_charge_range(),
            self.storage_ready(*old(ready)) ==> self.storage_ready(*final(ready)),
            self.record_storage_started(*old(ready)) ==> self.record_storage_started(*final(ready)),
            self.epoch_storage_started(*old(ready)) ==> self.epoch_storage_started(*final(ready)),
    {
        ready.actors.tracked_take()
    }

    pub(in crate::pool) closed spec fn epoch_storage_started(&self, ready: BankedReady) -> bool {
        &&& self.free_epochs.wf() && self.free_epochs.capacity() == self.epochs@.len() < FIRST_EPOCH
        &&& self.free_epochs.anchor_budget().is_some()
        &&& self.free_epochs.claim_catalog() == self.slot_actor_id()
        &&& (self.free_epochs.anchor_budget().unwrap().0, self.free_epochs.anchor_budget().unwrap().1)
            == (self.backing_budget(), self.epochs@.len() as int)
        &&& self.free_epochs.inventory_namespace() > self.backing_namespace()
        &&& self.free_epochs.inventory_namespace() > ready.epoch_ns.0
        &&& self.free_epochs.inventory_namespace() > ready.epoch_ns.1
        &&& self.free_epochs.started(ready.epoch_registration().0)
        &&& ready.charges.constant() == (self.backing_budget(), self.slot_actor_id(), self.capacity())
        &&& self.slot_actor_capacity() == self.capacity()
        &&& self.records@.len() == 2 * self.capacity() && self.epochs@.len() == 3 * self.capacity()
        &&& epoch::directory(self.epochs@, self.free_epochs.keys(), ready.epoch_ns.0, ready.epoch_ns.1,
            self.backing_budget(), self.epochs@.len() as int, self.backing_id())
        &&& self.backing_namespace() != ready.epoch_ns.0
        &&& self.backing_namespace() != ready.epoch_ns.1
    }

    pub(in crate::pool) closed spec fn record_storage_started(&self, ready: BankedReady) -> bool {
        &&& self.record_allocation_shape()
        &&& self.free_records.started(ready.record_registration().0)
        &&& record::directory(self.records@, self.free_records.keys(), ready.record_ns.0, ready.record_ns.1, ready.record_ns.2,
            (self.backing_budget(), self.epochs@.len() as int), self.backing_id(),
            (self.slot_actor_id(), self.capacity()), self.free_epochs.start_id())
        &&& self.backing_namespace() != ready.record_ns.1
    }

    pub(in crate::pool) closed spec fn storage_ready(&self, ready: BankedReady) -> bool {
        &&& self.record_storage_started(ready)
        &&& self.owns_debt_registry()
        &&& self.epoch_storage_started(ready)
        &&& ready.direct_charge_range() == Set::<int>::range(self.records@.len() as int, self.epochs@.len() as int)
    }

    pub(in crate::pool::banked_lifo) proof fn record_quota(&self, ready: BankedReady)
        requires self.record_allocation_shape(), self.epoch_storage_started(ready),
        ensures self.quota_layout(self.capacity()),
    {
        self.project_quota_layout(self.capacity());
    }

    pub(in crate::pool::banked_lifo) proof fn storage_quota(&self, ready: BankedReady)
        requires self.storage_ready(ready),
        ensures self.quota_layout(self.capacity()),
    {
        self.project_quota_layout(self.capacity());
    }

    pub(in crate::pool::banked_lifo) proof fn push_source<'a>(
        tracked &'a self, head: &LifoHead, ready: BankedReady, tracked roster: &'a RosterInvariant,
        tracked actor: Option<&'a SlotActor>, link_ns: int, view: ThreadView,
    ) -> (tracked source: CensusSource<'a>)
        requires
            head.uses(self, link_ns), head.record_operations_ready(self, ready), self.epoch_storage_started(ready),
            self.owns_debt_registry(),
            head.census_ready(self, *roster), actor.is_some() ==> actor.unwrap().instance_id() == self.slot_actor_id()
                && actor.unwrap().value().can_sponsor_record(),
        ensures
            source.authority_visible(view), source.candidate == actor,
            source.history.is_none(), source.floor.is_none(), source.previous_scan.is_none(), source.winner.is_none(), source.backing.namespace() == self.backing_namespace(),
            *source.records == self.free_records, *source.epochs == self.free_epochs,
            source.registered(self.free_records.start_id(), self.free_epochs.keys(), self.slot_actor_id(),
                self.capacity(), head.cohort_namespace(), self.backing_id(), self.debt_id()),
    {
        head.project_record_operations(self, ready);
        head.project_cohort(self, link_ns);
        head.project_cohort_namespace();
        CensusSource {
            records: &self.free_records, epochs: &self.free_epochs, roster,
            backing: self.allocator_backing(), debts: self.allocator_debts(),
            candidate: actor, sponsor: None, survivor: None, history: None, floor: None, previous_scan: None, completed: None,
            holder: None, raw: None, rejected: None, proposal: None, payment: None, winner: None,
        }
    }

    pub(in crate::pool::banked_lifo) proof fn record_allocation_range(&self, ready: BankedReady)
        requires self.storage_ready(ready),
        ensures self.record_allocation_shape(), self.free_records.started(ready.record_registration().0),
            self.epoch_storage_started(ready), self.record_storage_started(ready), self.owns_debt_registry(),
            self.slot_actor_capacity() == self.capacity(),
            self.free_records.wf(), self.free_records.capacity() == self.records@.len(),
    {}

    pub(in crate::pool::banked_lifo) proof fn project_record_storage(&self, ready: BankedReady)
        requires self.record_storage_started(ready),
        ensures self.record_allocation_shape(), self.free_records.started(ready.record_registration().0),
    {}

    pub(in crate::pool::banked_lifo) proof fn record_startup_namespaces(
        &self, ready: BankedReady, id: usize,
    )
        requires self.record_storage_started(ready), id < self.records@.len(),
        ensures
            self.records@[id as int].namespace() == ready.record_registration().1.0,
            self.records@[id as int].ref_count().namespace() == ready.record_registration().1.1,
            self.records@[id as int].debt_namespace() == ready.record_registration().1.2,
    {
        record::directory_entry(self.records@, self.free_records.keys(), ready.record_registration().1,
            (self.backing_budget(), self.epochs@.len() as int), self.backing_id(),
            (self.slot_actor_id(), self.capacity()), self.free_epochs.start_id(), id);
    }

    pub(in crate::pool::banked_lifo) proof fn take_epoch_charge(
        &self, tracked ready: &BankedReady, tracked right: DirectRight, tracked credit: OpenInvariantCredit,
    ) -> (tracked charge: epoch_charges::slots)
        requires
            self.epoch_storage_started(*ready), right.instance_id() == self.slot_actor_id(),
            right.element() < self.capacity(),
        ensures
            charge.instance_id() == self.backing_budget(), charge.element() == 2 * self.capacity() + right.element(),
            self.records@.len() <= charge.element() < self.epochs@.len(),
        opens_invariants [ready.charge_namespace()]
    {
        ChargePred::take(&ready.charges, credit, right)
    }

    pub(in crate::pool::banked_lifo) proof fn restore_epoch_charge(
        &self, tracked ready: &BankedReady, tracked charge: epoch_charges::slots, actor: nat, tracked credit: OpenInvariantCredit,
    ) -> (tracked right: DirectRight)
        requires
            self.epoch_storage_started(*ready), actor < self.capacity(),
            charge.instance_id() == self.backing_budget(), charge.element() == 2 * self.capacity() + actor,
        ensures right.instance_id() == self.slot_actor_id(), right.element() == actor,
        opens_invariants [ready.charge_namespace()]
    {
        ChargePred::restore(&ready.charges, credit, charge, actor)
    }

    pub(in crate::pool::banked_lifo) proof fn charge_push(
        tracked &self, tracked ready: &BankedReady, tracked actor: &SlotActor, slot: u32, tracked idle: RawActorRight,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked held: (epoch_charges::slots, SuspendedPin))
        requires
            self.epoch_storage_started(*ready),
            actor.instance_id() == self.slot_actor_id(), actor.value() == ActorPhase::Reserved(slot),
            idle.instance_id() == self.slot_actor_id(), idle.key() == actor.key(), idle.value().is_none(),
        ensures
            held.0.instance_id() == self.backing_budget(), held.0.element() == 2 * self.capacity() + actor.key(),
            self.records@.len() <= held.0.element() < self.epochs@.len(),
            held.1.instance_id() == self.slot_actor_id(), held.1.element() == actor.key(), actor.key() < self.capacity(),
        opens_invariants [ready.charge_namespace()]
    {
        let tracked catalog = self.slot_actor_catalog();
        catalog.expose(actor);
        let tracked (Tracked(right), Tracked(suspended)) = catalog.suspend_pin(actor.key(), slot, actor, idle);
        (self.take_epoch_charge(ready, right, credit), suspended)
    }

    pub(in crate::pool::banked_lifo) proof fn resume_push(
        tracked &self, tracked ready: &BankedReady, tracked charge: epoch_charges::slots, tracked suspended: SuspendedPin,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked idle: RawActorRight)
        requires
            self.epoch_storage_started(*ready), suspended.instance_id() == self.slot_actor_id(),
            suspended.element() < self.capacity(),
            charge.instance_id() == self.backing_budget(), charge.element() == 2 * self.capacity() + suspended.element(),
        ensures
            idle.instance_id() == self.slot_actor_id(), idle.key() == suspended.element(), idle.value().is_none(),
        opens_invariants [ready.charge_namespace()]
    {
        let tracked right = self.restore_epoch_charge(ready, charge, suspended.element(), credit);
        self.slot_actor_catalog().resume_pin(suspended.element(), right, suspended)
    }

    pub(in crate::pool::banked_lifo) proof fn epoch_allocation_entry(
        &self, ready: BankedReady, id: usize,
    )
        requires
            self.epoch_storage_started(ready),
            id < self.epochs@.len() || self.free_epochs.keys().dom().contains(id as nat),
        ensures
            id < self.epochs@.len(),
            self.free_epochs.wf(), self.free_epochs.started(ready.epoch_registration().0),
            self.free_epochs.anchor_budget().is_some(),
            (self.free_epochs.anchor_budget().unwrap().0, self.free_epochs.anchor_budget().unwrap().1)
                == (self.backing_budget(), self.epochs@.len() as int),
            self.free_epochs.keys().dom().contains(id as nat),
            self.free_epochs.keys()[id as nat] == self.epochs@[id as int].key(),
            self.epochs@[id as int].wf(), !self.epochs@[id as int].permanent(),
            self.epochs@[id as int].key().index == id,
            self.epochs@[id as int].key().is_epoch,
            self.epochs@[id as int].key().budget == (self.backing_budget(), self.epochs@.len() as int),
            self.epochs@[id as int].key().registry == self.free_epochs.start_id(),
            self.epochs@[id as int].ref_count().key().1 == self.backing_budget(),
            self.epochs@[id as int].ref_count().key().2 == self.epochs@.len(),
            self.epochs@[id as int].ref_count().key().3 == self.backing_id(),
            self.epochs@[id as int].namespace() == ready.epoch_registration().1.0,
            self.epochs@[id as int].ref_count().namespace() == ready.epoch_registration().1.1,
            self.epochs@[id as int].namespace() != self.backing_namespace(),
            self.epochs@[id as int].ref_count().namespace() != self.backing_namespace(),
            self.free_epochs.inventory_namespace() > self.backing_namespace(),
            self.free_epochs.inventory_namespace() > self.epochs@[id as int].namespace(),
            self.free_epochs.inventory_namespace() > self.epochs@[id as int].ref_count().namespace(),
    {
        epoch::directory_entry(self.epochs@, self.free_epochs.keys(), ready.epoch_ns.0,
            ready.epoch_ns.1, self.backing_budget(), self.epochs@.len() as int, self.backing_id(), id);
        self.free_epochs.registered_key(id);
    }

    pub(in crate::pool::banked_lifo) proof fn epoch_catalog(&self, ready: BankedReady)
        requires self.epoch_storage_started(ready),
        ensures self.free_epochs.claim_catalog() == self.slot_actor_id(), self.slot_actor_capacity() == self.capacity(),
    {}

    pub(in crate::pool::banked_lifo) proof fn epoch_allocation_range(&self, ready: BankedReady)
        requires self.epoch_storage_started(ready),
        ensures self.free_epochs.wf(), self.free_epochs.started(ready.epoch_registration().0),
            self.free_epochs.capacity() == self.epochs@.len() < FIRST_EPOCH,
            self.free_epochs.anchor_budget().is_some(),
            (self.free_epochs.anchor_budget().unwrap().0, self.free_epochs.anchor_budget().unwrap().1)
                == (self.backing_budget(), self.epochs@.len() as int),
    {}

    pub(in crate::pool) proof fn split_initial(
        tracked &self, tracked initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> (tracked result: (Map<nat, LinkOwner>, BankedReady))
        requires self.prepared(initial, view, record_ns, epoch_ns, link_ns, capacity, full),
        ensures
            result.0 == initial.owners(), self.head_input(result.0, view, link_ns, full),
            !full ==> self.initial_loose_links(result.0, view, false),
            self.storage_ready(result.1), self.epoch_storage_started(result.1), self.record_storage_started(result.1),
            result.1.record_registration().1 == (record_ns.0, record_ns.1, record_ns.2),
            result.1.epoch_registration().1 == (epoch_ns.0, epoch_ns.1),
            self.quota_layout(capacity),
            self.has_initial_slot_actors(result.1), self.has_head_startup(result.1),
            result.1.direct_charge_range() == Set::<int>::range(2 * capacity as int, 3 * capacity as int),
            self.backing_namespace() == backing_namespace(record_ns, epoch_ns),
            self.record_inventory_namespace() == record_inventory_namespace(record_ns),
            self.epoch_inventory_namespace() == epoch_inventory_namespace(record_ns, epoch_ns),
    {
        self.confirm_head_input(initial.owners(), view, link_ns, full);
        self.project_quota_layout(capacity);
        self.confirm_record_allocation_shape((record_ns.0, record_ns.1, record_ns.2));
        let tracked records = self.free_records.start(initial.record_start);
        let tracked epochs = self.free_epochs.start(initial.epoch_start);
        let tracked charges = ChargePred::start(initial.charges, self.slot_actor_id(), capacity,
            epoch_inventory_namespace(record_ns, epoch_ns) + 1);
        (initial.owners, BankedReady { actors: Some(initial.actors), head_start: Some(initial.head_start), records, epochs, charges, epoch_ns: (epoch_ns.0, epoch_ns.1),
            record_ns: (record_ns.0, record_ns.1, record_ns.2) })
    }

    pub(in crate::pool) closed spec fn prepared(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> bool {
        self.has_initialized_storage(initial, view, record_ns, epoch_ns, link_ns, capacity, full)
    }

    pub(in crate::pool::banked_lifo) proof fn confirm_prepared(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    )
        requires self.has_initialized_storage(initial, view, record_ns, epoch_ns, link_ns, capacity, full),
        ensures
            self.prepared(initial, view, record_ns, epoch_ns, link_ns, capacity, full),
            self.head_input(initial.owners(), view, link_ns, full),
    {
        self.confirm_head_input(initial.owners(), view, link_ns, full);
    }

    pub(in crate::pool::banked_lifo) open spec fn has_initialized_storage(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> bool {
        let record_count = 2 * (capacity as int);
        let epoch_count = 3 * (capacity as int);
        &&& self.encoding.wf() && self.encoding.capacity() == capacity && self.capacity() == capacity
        &&& self.records@.len() == record_count && self.epochs@.len() == epoch_count < FIRST_EPOCH
        &&& self.links@.len() == capacity
        &&& initial_links(self.links@, initial.owners, view, capacity, full, link_ns)
        &&& self.fresh_slot_actors(initial.actors)
        &&& self.fresh_head_start(initial.head_start)
        &&& self.free_records.wf() && self.free_records.capacity() == record_count
        &&& self.free_records.anchor_budget().is_none()
        &&& self.record_proposals_registered()
        &&& self.owns_debt_registry()
        &&& self.free_epochs.wf() && self.free_epochs.capacity() == epoch_count
        &&& self.free_epochs.anchor_budget().is_some()
        &&& self.free_epochs.claim_catalog() == self.slot_actor_id()
        &&& (self.free_epochs.anchor_budget().unwrap().0, self.free_epochs.anchor_budget().unwrap().1)
            == (initial.charges.instance_id(), epoch_count)
        &&& self.free_epochs.inventory_namespace() == epoch_inventory_namespace(record_ns, epoch_ns)
        &&& self.free_records.namespace() == record_ns.3 && self.free_epochs.namespace() == epoch_ns.2
        &&& self.free_records.inventory_namespace() == record_inventory_namespace(record_ns)
        &&& record::directory(self.records@, self.free_records.keys(), record_ns.0, record_ns.1, record_ns.2,
            (initial.charges.instance_id(), epoch_count), self.backing_id(), (self.slot_actor_id(), self.capacity()), self.free_epochs.start_id())
        &&& epoch::directory(self.epochs@, self.free_epochs.keys(), epoch_ns.0, epoch_ns.1,
            initial.charges.instance_id(), epoch_count, self.backing_id())
        &&& self.backing_budget() == initial.charges.instance_id()
        &&& self.backing_catalog() == self.slot_actor_id()
        &&& self.backing_namespace() == backing_namespace(record_ns, epoch_ns)
        &&& initial.record_start.instance_id() == self.free_records.start_id()
        &&& initial.epoch_start.instance_id() == self.free_epochs.start_id()
        &&& initial.charges.set() == Set::<int>::range(record_count, epoch_count)
    }
}

pub(in crate::pool::banked_lifo) tracked struct RecordClaim {
    pub ghost key: MetadataKey,
    pub tracked bit: IdLease,
    pub tracked vacancy: VacantRecord,
    pub tracked revision: bitmap_inventory::samples,
}

pub(in crate::pool::banked_lifo) tracked struct RecordAllocation {
    pub tracked claim: Option<RecordClaim>,
    pub tracked inspected: Map<nat, WordObservation>,
    pub ghost sweep: Option<SweepResult>,
}

pub(in crate::pool::banked_lifo) tracked struct StartedEpoch {
    pub tracked lease: EpochLease,
    pub tracked pending: PendingEpoch,
    pub tracked revision: bitmap_inventory::samples,
    pub ghost bit: IdLease,
    pub ghost vacancy: VacantEpoch,
    pub ghost claimed: ThreadView,
    pub ghost publication: EpochStartPublication,
}

pub(in crate::pool::banked_lifo) tracked struct EpochAllocation {
    pub tracked started: Option<StartedEpoch>,
    pub tracked charge: Option<epoch_charges::slots>,
    pub tracked inspected: Map<nat, WordObservation>,
    pub ghost sweep: Option<SweepResult>,
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn witnessed_epoch_start(
        &self, ready: BankedReady, id: usize, started: StartedEpoch, charge: epoch_charges::slots,
        invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let key = self.epochs@[id as int].key();
        let revision = started.revision.value();
        let lease = started.lease;
        let pending = started.pending;
        let domain = (self.link_directory(), self.capacity());
        &&& id < self.epochs@.len()
        &&& self.free_epochs.owns(id, started.bit)
        &&& started.claimed.contains(invoked) && started.claimed.contains(started.bit.release_view)
        &&& self.free_epochs.keys().dom().contains(id as nat)
        &&& self.free_epochs.keys()[id as nat] == key
        &&& started.vacancy.ready_at(key, started.claimed)
        &&& started.revision.instance_id() == self.free_epochs.inventory_id()
        &&& revision.valid() && revision.counted() && started.revision.key() == revision.revision
        &&& started.bit.occupation_id().birth == revision.revision
        &&& revision.changed_birth == Some(started.bit.occupation_id().birth)
        &&& revision.occupied.contains(id as nat) && revision.change.is_some()
        &&& revision.change.unwrap().index() == id
        &&& revision.change.unwrap().before.loc() == self.free_epochs.word_at(id).unwrap().0
        &&& !revision.change.unwrap().available
        &&& revision.change.unwrap().acquired(started.bit, invoked, started.claimed)
        &&& lease.acquired(key, returned) && lease.idle() && lease.backing == self.backing_id()
        &&& lease.pin.element().0 == charge.element() && lease.written() == returned
        &&& lease.origin.value().binding.is_some()
        &&& lease.origin.value().binding.unwrap().matches(&self.free_epochs, id)
        &&& lease.origin.value().binding.unwrap().registered_by(ready.epoch_registration().0)
        &&& lease.origin.value().binding.unwrap().instance == started.bit.instance_id()
        &&& lease.origin.value().binding.unwrap().bit == started.bit.bit()
        &&& lease.origin.value().binding.unwrap().occupation == started.bit.occupation_id()
        &&& lease.origin.value().reset.cursor.last > started.vacancy.writer@.cursor.last
        &&& lease.origin.value().reset.suffix.last > started.vacancy.writer@.suffix.last
        &&& started.publication.witnessed(key, started.vacancy.zero.zero.value(), started.claimed, returned)
        &&& lease.point == started.publication.after
        &&& lease.pin.element().1 == started.publication.event.timestamp
        &&& pending.wf() && pending.covered(self.backing_id())
        &&& pending.epoch() == (EpochIdentity { key, birth: Some(started.publication.event.timestamp) })
        &&& pending.domain() == domain
        &&& lease.origin.value().reset.pending == Some(pending.instance())
        &&& lease.origin.value().reset.domain == Some(domain)
        &&& pending.pending() == 0 && pending.cut().is_none() && pending.suffix().is_none()
        &&& pending.binding().is_none() && pending.sealed().is_none() && pending.installed().is_none()
    }
}

} // verus!
