// verus: proven
//! Counted and inline epoch ownership for record storage.

use super::encoding::{Encoding, FIRST_EPOCH};
use super::epoch::Epoch;
use super::fast::FastHead;
use super::free_ids::{FreeIds, FreeWord, StorageError, words_for};
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::link::{initial_links, keep_initialized_links_in_view};
use super::record::{NO_DEBT, Record};
#[cfg(verus_keep_ghost)]
use super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::tagged::{cohort_encoding, tag};
#[cfg(verus_keep_ghost)]
use super::trusted::AvailabilityObservation;
#[cfg(verus_keep_ghost)]
use super::trusted::CohortRoots;
#[cfg(verus_keep_ghost)]
use super::trusted::RawActorRight;
#[cfg(verus_keep_ghost)]
use super::trusted::SlotActor;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::EpochRegistration;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{BackingPred, MemberHandle, MemberMode, RecordSupport};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{OwnedChain, initial_directory, initial_order, top};
#[cfg(verus_keep_ghost)]
use super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::{DebtCommitted, DebtCustody, DebtSettlement};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{describes_links, matches_publication};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{
    CohortPin, CohortSample, RootBudget, RootDependency, RootPinSource, debt_on_head, exact_debt,
    has_predecessor, registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{CohortAvailability, CohortReady, MarkObservation};
use super::trusted::{BackingInvariant, DebtInvariant, SlotActorCatalog};
#[cfg(verus_keep_ghost)]
use super::trusted::{LinkDirectory, LinkOwner, owns_write};
#[cfg(verus_keep_ghost)]
use super::word::UNINITIALIZED;
use super::word::{COHORT, END};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, load_acquire, load_relaxed, update_success,
};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::epoch::EpochRetirement;
#[cfg(verus_keep_ghost)]
use super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{EpochIdentity, EpochLifetime, RetainOrigin};
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease};
#[cfg(verus_keep_ghost)]
use super::trusted::inventory::bitmap_inventory;
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::{EpochRead, FieldState, FieldWrites, VacantRecord};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{DebtDraft, EscrowRight, RawRetainer, RootPublication};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{RecordDecrement, ReferenceUnits};
#[cfg(verus_keep_ghost)]
use super::trusted::rejected_records::{RejectedHandoff, RejectedRetirement, covers_handoff};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool) struct BankedLifo {
    pub(super) encoding: Encoding,
    pub(super) free_records: FreeIds,
    pub(super) free_epochs: FreeIds,
    pub(super) records: Vec<Record>,
    pub(super) epochs: Vec<Epoch>,
    pub(super) links: Vec<NextLink>,
    #[allow(dead_code, reason = "slot actors are proof-only")]
    pub(super) slot_actors: Tracked<SlotActorCatalog>,
    #[allow(dead_code, reason = "only proofs use the epoch backing registry")]
    pub(super) backing: Tracked<BackingInvariant>,
    #[allow(dead_code, reason = "only proofs use the predecessor debt custody")]
    pub(super) debt_custody: Tracked<DebtInvariant>,
}

pub(in crate::pool) struct LifoHead {
    pub(super) fast: FastHead,
    pub(super) initial_epoch: Epoch,
}

impl LifoHead {
    pub(in crate::pool) closed spec fn links(&self) -> LinkDirectory {
        self.fast.tagged.directory()
    }

    pub(in crate::pool) closed spec fn uses(&self, lifo: &BankedLifo, link_ns: int) -> bool {
        &&& lifo.encoding.wf()
        &&& lifo.links@.len() == lifo.capacity() < END
        &&& self.fast.wf()
        &&& self.fast.tagged.actor_registration().0 == lifo.slot_actor_id()
        &&& self.fast.tagged.record_registry() == lifo.free_records.start_id()
        &&& self.fast.tagged.registered_records() == lifo.free_records.keys()
        &&& self.fast.tagged.registered_epochs() == lifo.free_epochs.keys()
        &&& self.fast.tagged.backing_id() == lifo.backing_id()
        &&& self.fast.tagged.debt_id() == lifo.debt_id()
        &&& self.initial_epoch.ref_count().owns_backing(lifo.backing@)
        &&& self.initial_epoch.namespace() != lifo.backing_namespace()
        &&& self.fast.uses_links(lifo.links@, link_ns)
        &&& self.fast.tagged.directory() == lifo.link_directory()
        &&& self.initial_epoch.wf() && self.initial_epoch.permanent()
        &&& self.initial_epoch.access_domain(EpochAccess::Permanent) == Some((lifo.link_directory(), lifo.capacity()))
        &&& self.fast.tagged.inline_registration() == EpochRegistration {
            identity: EpochIdentity { key: self.initial_epoch.key(), birth: None },
            presence: self.initial_epoch.presence_id(),
            reset_at: self.initial_epoch.access_reset(EpochAccess::Permanent).cursor.last,
            cursor_point: self.initial_epoch.access_reset(EpochAccess::Permanent).cursor.point,
            inline_reset: Some(self.initial_epoch.access_reset(EpochAccess::Permanent)),
            pending: self.initial_epoch.access_pending_id(EpochAccess::Permanent).unwrap(),
            domain: (lifo.link_directory(), lifo.capacity()),
        }
    }

    pub(super) proof fn project_cohort(&self, lifo: &BankedLifo, link_ns: int)
        requires self.uses(lifo, link_ns),
        ensures
            self.fast.tagged.wf(), lifo.encoding == cohort_encoding(self.fast.tagged.capacity()),
            lifo.encoding.wf(), self.fast.tagged.directory() == lifo.link_directory(),
            lifo.capacity() == self.fast.tagged.capacity(),
            self.fast.tagged.actor_registration().0 == lifo.slot_actor_id(),
            self.fast.tagged.record_registry() == lifo.free_records.start_id(),
            self.fast.tagged.registered_records() == lifo.free_records.keys(),
            self.fast.tagged.registered_epochs() == lifo.free_epochs.keys(),
            self.fast.tagged.backing_id() == lifo.backing_id(),
            self.fast.tagged.debt_id() == lifo.debt_id(),
    {
    }

    pub(super) proof fn project_link(&self, lifo: &BankedLifo, slot: u32, link_ns: int)
        requires self.uses(lifo, link_ns), slot < lifo.capacity(),
        ensures
            slot < lifo.links@.len(), lifo.links@[slot as int].wf(),
            lifo.links@[slot as int].capacity() == lifo.capacity(),
            lifo.link_directory().dom().contains(slot as nat),
            lifo.link_directory()[slot as nat] == (lifo.links@[slot as int].loc(), lifo.links@[slot as int].history_id()),
    {
        assert(self.fast.uses_links(lifo.links@, link_ns));
    }

    pub(super) proof fn project_links(&self, lifo: &BankedLifo, link_ns: int)
        requires self.uses(lifo, link_ns),
        ensures
            self.fast.wf(), self.fast.uses_links(lifo.links@, link_ns),
            lifo.links@.len() == lifo.capacity() < END,
            describes_links(lifo.link_directory(), lifo.links@),
            forall|index: int| 0 <= index < lifo.links@.len() ==> {
                let link = #[trigger] lifo.links@[index];
                link.wf() && link.namespace() == link_ns
            },
    {
        assert forall|slot: nat| slot < lifo.links@.len() implies {
            let link = #[trigger] lifo.links@[slot as int];
            &&& lifo.link_directory().dom().contains(slot)
            &&& lifo.link_directory()[slot] == (link.loc(), link.history_id())
        } by {
            assert(self.fast.uses_links(lifo.links@, link_ns));
        }
    }

    pub(super) proof fn project_inline_backing(&self, lifo: &BankedLifo, link_ns: int)
        requires self.uses(lifo, link_ns),
        ensures
            self.initial_epoch.wf(), self.initial_epoch.permanent(),
            self.initial_epoch.ref_count().owns_backing(lifo.backing@),
            self.initial_epoch.ref_count().key().3 == lifo.backing_id(),
            self.initial_epoch.namespace() != lifo.backing@.namespace(),
            self.fast.tagged.inline_registration() == (EpochRegistration {
                identity: EpochIdentity { key: self.initial_epoch.key(), birth: None },
                presence: self.initial_epoch.presence_id(),
                reset_at: self.initial_epoch.access_reset(EpochAccess::Permanent).cursor.last,
                cursor_point: self.initial_epoch.access_reset(EpochAccess::Permanent).cursor.point,
                inline_reset: Some(self.initial_epoch.access_reset(EpochAccess::Permanent)),
                pending: self.initial_epoch.access_pending_id(EpochAccess::Permanent).unwrap(),
                domain: (lifo.link_directory(), lifo.capacity()),
            }),
            self.initial_epoch.access_domain(EpochAccess::Permanent) == Some((lifo.link_directory(), lifo.capacity())),
            describes_links(lifo.link_directory(), lifo.links@), lifo.links@.len() == lifo.capacity(),
    {
    }

    pub(in crate::pool) closed spec fn witnessed_emptiness(
        &self, lifo: &BankedLifo, empty: bool, invoked: ThreadView, returned: ThreadView,
        witness: AvailabilityObservation,
    ) -> bool {
        &&& witness.selector.during(self.fast.tagged.loc(), self.fast.tagged.history_id(), witness.tagged, invoked, returned)
        &&& witness.selector.witnessed(self.fast.tagged.loc(), self.fast.tagged.history_id(), witness.tagged, invoked, witness.selector_exit)
        &&& witness.cohort.is_some() == (tag(witness.tagged) == COHORT)
        &&& if witness.cohort.is_some() {
            let read = witness.cohort.unwrap();
            &&& read.entered.contains(invoked) && read.entered.contains(witness.selector_exit)
            &&& read.before.loc() == self.fast.tagged.cohort_loc()
            &&& read.after.loc() == self.fast.tagged.cohort_loc()
            &&& read.before.hist().is_max_timestamp(read.event.load_timestamp)
            &&& read.after.hist().is_max_timestamp(read.event.load_timestamp + 1)
            &&& read.event.success_order == Ordering::Acquire
            &&& read.event.failure_order.is_none() && read.event.weak.is_none()
            &&& update_success(read.before, read.after, read.entered, returned, read.word, read.word, Ordering::Acquire, read.event)
            &&& lifo.encoding.valid(read.available, read.record)
            &&& lifo.encoding.word(read.available, read.record) == read.word
            &&& empty == (read.available == 0)
        } else {
            returned == witness.selector_exit && empty == (witness.tagged as u32 == END)
        }
    }

    pub(in crate::pool) closed spec fn actor_ordinal(&self) -> nat {
        self.fast.tagged.actor_registration().1
    }

    pub(in crate::pool) closed spec fn selector_identity(&self) -> (CellId, InstanceId) {
        (self.fast.tagged.loc(), self.fast.tagged.history_id())
    }

    pub(in crate::pool) closed spec fn cohort_location(&self) -> CellId {
        self.fast.tagged.cohort_loc()
    }

    pub(in crate::pool) proof fn project_emptiness(
        &self, lifo: &BankedLifo, empty: bool, invoked: ThreadView, returned: ThreadView,
        witness: AvailabilityObservation,
    )
        requires self.witnessed_emptiness(lifo, empty, invoked, returned, witness),
        ensures witness.during(self.selector_identity(), self.cohort_location(), empty, invoked, returned),
            witness.cohort_decodes(lifo.capacity()),
    {
        witness.expose(lifo.capacity());
    }

    pub(in crate::pool) closed spec fn started(
        &self, lifo: &BankedLifo, view: ThreadView, owners: Map<nat, LinkOwner>,
        ns: int, head_ns: (int, int, int), epoch_ns: (int, int), full: bool,
    ) -> bool {
        &&& self.uses(lifo, ns)
        &&& self.fast.tagged.directory() == initial_directory(lifo.links@, owners.dom())
        &&& self.fast.namespaces() === seq![head_ns.0, head_ns.1, head_ns.2]
        &&& self.fast.tagged.initial_chain().order == initial_order(lifo.encoding.capacity(), full)
        &&& if full { self.fast.tagged.initial_chain().owners == owners }
            else { self.fast.tagged.initial_chain().owners.dom().is_empty() }
        &&& self.initial_epoch.wf() && self.initial_epoch.permanent()
        &&& self.initial_epoch.key().index == FIRST_EPOCH
        &&& self.initial_epoch.namespace() == epoch_ns.0
        &&& self.initial_epoch.ref_count().namespace() == epoch_ns.1
        &&& self.initial_epoch.initial_seen(view)
    }
}

impl BankedLifo {
    pub(super) closed spec fn backing_id(&self) -> InstanceId {
        self.backing@.constant().1
    }

    pub(super) closed spec fn debt_id(&self) -> InstanceId {
        self.debt_custody@.constant().1
    }

    pub(in crate::pool) closed spec fn owns_debt_registry(&self) -> bool {
        self.debt_custody@.constant().0 == self.free_records.start_id()
    }

    pub(in crate::pool) closed spec fn debt_namespace(&self) -> int {
        self.debt_custody@.namespace()
    }

    pub(in crate::pool) closed spec fn backing_namespace(&self) -> int {
        self.backing@.namespace()
    }

    pub(super) closed spec fn backing_budget(&self) -> InstanceId {
        self.backing@.constant().0
    }

    pub(super) closed spec fn backing_catalog(&self) -> InstanceId {
        self.backing@.constant().2
    }

    pub(super) proof fn allocator_backing(tracked &self) -> (tracked backing: &BackingInvariant)
        ensures *backing == self.backing@, backing.constant() == (self.backing_budget(), self.backing_id(), self.backing_catalog()),
            backing.namespace() == self.backing_namespace(),
    {
        self.backing.borrow()
    }

    pub(super) open spec fn debt_settlement_input(
        &self, id: usize, held: RecordSupport, amount: u64, commit: Option<&DebtCommitted>, view: ThreadView,
    ) -> bool {
        &&& held.snapshot().is_some() == (id != FIRST_EPOCH)
        &&& id == FIRST_EPOCH ==> commit.is_none()
        &&& self.owns_debt_registry() && held.for_registry(self.backing_id())
        &&& held.snapshot().is_some() ==> {
            let units = held.snapshot().unwrap();
            let cell = self.records@[id as int];
            &&& self.record_at(id)
            &&& units.acquired(cell.ref_count(), view, amount)
            &&& self.backing_namespace() != cell.namespace()
            &&& self.backing_namespace() != cell.debt_namespace()
            &&& self.backing_namespace() != self.debt_namespace()
            &&& self.debt_namespace() != cell.namespace()
            &&& self.debt_namespace() != cell.ref_count().namespace()
            &&& commit.is_some() == has_predecessor(units.publication.value())
            &&& commit.is_some() ==> {
                let receipt = commit.unwrap();
                &&& receipt.instance_id() == self.debt_id()
                &&& receipt.key() == (cell.ref_count().id(), units.birth)
                &&& receipt.value().candidate == units.publication.value()
                &&& view.contains(receipt.value().view)
                &&& receipt.value().units.is_some() ==> {
                    let previous = receipt.value().units.unwrap().publication.value();
                    &&& self.record_at(previous.binding.key.index)
                    &&& previous.backed_by(self.backing_id())
                    &&& self.records@[previous.binding.key.index as int].key() == previous.binding.key
                    &&& self.epoch_at(previous.epoch.index(), previous.epoch)
                }
            }
        }
    }

    pub(super) proof fn allocator_debts(tracked &self) -> (tracked debts: &DebtInvariant)
        requires self.owns_debt_registry(),
        ensures debts.constant() == (self.free_records.start_id(), self.debt_id()),
            debts.namespace() == self.debt_namespace(),
    {
        self.debt_custody.borrow()
    }

    pub(in crate::pool) fn array_fits<T>(count: usize) -> (fits: bool)
        ensures fits == (count as nat * size_of::<T>() as nat <= isize::MAX as nat),
        opens_invariants none
        no_unwind
    {
        let count = count as u128;
        let width = size_of::<T>() as u128;
        proof {
            assert(count * width <= (u64::MAX as int) * (u64::MAX as int)) by (nonlinear_arith)
                requires count <= u64::MAX, width <= u64::MAX,;
        }
        count * width <= isize::MAX as u128
    }

    pub(in crate::pool) closed spec fn capacity(&self) -> u32 { self.encoding.capacity() }

    pub(in crate::pool) open spec fn initial_loose_links(
        &self, owners: Map<nat, LinkOwner>, view: ThreadView, full: bool,
    ) -> bool {
        &&& forall|index: nat| #[trigger] owners.dom().contains(index) <==> !full && index < self.capacity()
        &&& forall|index: nat| #[trigger] owners.dom().contains(index)
            ==> owns_write(self.link_directory(), index, owners[index], view)
    }

    pub(in crate::pool) closed spec fn link_directory(&self) -> LinkDirectory {
        initial_directory(self.links@, Set::<nat>::range(0, self.links@.len()))
    }

    pub(in crate::pool) closed spec fn successor_input(&self, slot: u32, owner: LinkOwner, view: ThreadView) -> bool {
        &&& slot < self.links@.len()
        &&& self.links@[slot as int].wf()
        &&& owns_write(self.link_directory(), slot as nat, owner, view)
    }

    pub(in crate::pool) proof fn owns_successor(
        &self, head: &LifoHead, slot: u32, owner: LinkOwner, view: ThreadView, link_ns: int,
    )
        requires head.uses(self, link_ns), slot < self.capacity(), owns_write(head.links(), slot as nat, owner, view),
        ensures self.successor_input(slot, owner, view),
    {}

    pub(in crate::pool) closed spec fn head_input(
        &self, owners: Map<nat, LinkOwner>, view: ThreadView, link_ns: int, full: bool,
    ) -> bool {
        &&& self.encoding.wf()
        &&& self.links@.len() == self.encoding.capacity()
        &&& initial_links(self.links@, owners, view, self.encoding.capacity(), full, link_ns)
    }

    pub(super) proof fn confirm_head_input(
        &self, owners: Map<nat, LinkOwner>, view: ThreadView, link_ns: int, full: bool,
    )
        requires
            self.encoding.wf(),
            self.links@.len() == self.encoding.capacity(),
            initial_links(self.links@, owners, view, self.encoding.capacity(), full, link_ns),
        ensures
            self.head_input(owners, view, link_ns, full),
            !full ==> self.initial_loose_links(owners, view, false),
    {
        if !full {
            assert forall|index: nat| #[trigger] owners.dom().contains(index) implies
                owns_write(self.link_directory(), index, owners[index], view) by {
                let link = self.links@[index as int];
                assert(link.current_write_seen(owners[index], view));
                assert(self.link_directory().dom().contains(index));
                assert(self.link_directory()[index] == (link.loc(), link.history_id()));
            }
        }
    }

    pub(in crate::pool) closed spec fn storage_fits(capacity: u32) -> bool {
        let size = capacity as nat;
        let records = 2 * size;
        let epochs = 3 * size;
        &&& epochs < FIRST_EPOCH
        &&& size * size_of::<NextLink>() as nat <= isize::MAX as nat
        &&& records * size_of::<Record>() as nat <= isize::MAX as nat
        &&& epochs * size_of::<Epoch>() as nat <= isize::MAX as nat
        &&& super::free_ids::ceil_words(records) * size_of::<FreeWord>() as nat <= isize::MAX as nat
        &&& super::free_ids::ceil_words(epochs) * size_of::<FreeWord>() as nat <= isize::MAX as nat
    }

    pub(super) closed spec fn record_at(&self, id: usize) -> bool {
        &&& id != FIRST_EPOCH && id < self.records@.len()
        &&& self.records@[id as int].wf()
        &&& self.free_records.wf() && self.free_records.anchor_budget().is_none()
        &&& self.free_records.keys().dom().contains(id as nat)
        &&& self.free_records.keys()[id as nat] == self.records@[id as int].key()
        &&& self.records@[id as int].key().index == id
        &&& self.records@[id as int].key().budget == (self.backing_budget(), self.epochs@.len() as int)
        &&& self.records@[id as int].ref_count().backing_id() == self.backing_id()
        &&& self.records@[id as int].ref_count().slot_catalog() == (self.slot_actor_id(), self.capacity())
        &&& self.backing_catalog() == self.slot_actor_id()
        &&& self.slot_actor_capacity() == self.capacity()
        &&& self.records@[id as int].ref_count().epoch_ids() == self.free_epochs.start_id()
        &&& self.records@[id as int].ref_count().namespace() != self.backing_namespace()
        &&& self.free_records.namespace() != self.backing_namespace()
        &&& self.records@[id as int].ref_count().namespace() < self.free_epochs.inventory_namespace()
        &&& self.records@[id as int].key().registry == self.free_records.start_id()
    }

    pub(super) open spec fn record_proposals_registered(&self) -> bool {
        &&& self.free_records.proposal_registry().is_some()
        &&& (self.free_records.proposal_registry().unwrap().0, self.free_records.proposal_registry().unwrap().1)
            == (self.slot_actor_id(), self.backing_id())
    }

    pub(super) open spec fn record_allocation_shape(&self) -> bool {
        &&& self.encoding.wf() && self.record_proposals_registered()
        &&& self.backing_catalog() == self.slot_actor_id()
        &&& self.records@.len() == 2 * (self.encoding.capacity() as int)
        &&& self.free_records.wf() && self.free_records.anchor_budget().is_none()
        &&& self.free_records.capacity() == self.records@.len()
        &&& forall|id: usize| id < self.records@.len() ==> #[trigger] self.record_at(id)
    }

    pub(super) proof fn confirm_record_allocation_shape(&self, ns: (int, int, int))
        requires
            self.encoding.wf(), self.record_proposals_registered(), self.records@.len() == 2 * (self.encoding.capacity() as int),
            self.free_records.wf(), self.free_records.anchor_budget().is_none(),
            self.free_records.capacity() == self.records@.len(),
            self.backing_namespace() != ns.1, self.slot_actor_capacity() == self.capacity(),
            self.backing_catalog() == self.slot_actor_id(),
            self.free_records.namespace() != self.backing_namespace(),
            ns.1 < self.free_epochs.inventory_namespace(),
            super::record::directory(self.records@, self.free_records.keys(), ns.0, ns.1, ns.2,
                (self.backing_budget(), self.epochs@.len() as int), self.backing_id(), (self.slot_actor_id(), self.capacity()), self.free_epochs.start_id()),
        ensures self.record_allocation_shape(),
    {
        assert forall|id: usize| id < self.records@.len() implies #[trigger] self.record_at(id) by {
            super::record::directory_entry(self.records@, self.free_records.keys(), ns,
                (self.backing_budget(), self.epochs@.len() as int), self.backing_id(), (self.slot_actor_id(), self.capacity()), self.free_epochs.start_id(), id);
            self.free_records.registered_key(id);
        }
    }

    pub(super) proof fn project_record_at(&self, id: usize)
        requires self.record_at(id),
        ensures
            id != FIRST_EPOCH && id < self.records@.len(),
            self.records@[id as int].wf(), self.records@[id as int].ref_count().wf(),
            self.records@[id as int].key().registry == self.free_records.start_id(),
            self.records@[id as int].key().index == id,
            self.records@[id as int].ref_count().backing_id() == self.backing_id(),
            self.records@[id as int].ref_count().namespace() != self.backing_namespace(),
            self.free_records.namespace() != self.backing_namespace(),
            self.records@[id as int].ref_count().namespace() < self.free_epochs.inventory_namespace(),
            self.records@[id as int].ref_count().slot_catalog() == (self.slot_actor_id(), self.capacity()),
            self.backing_catalog() == self.slot_actor_id(),
            self.slot_actor_capacity() == self.capacity(),
            self.records@[id as int].ref_count().epoch_ids() == self.free_epochs.start_id(),
            self.free_records.keys().dom().contains(id as nat),
            self.free_records.keys()[id as nat] == self.records@[id as int].key(),
            self.records@[id as int].key().budget == (self.backing_budget(), self.epochs@.len() as int),
            !self.records@[id as int].key().is_epoch,
    {
        let entry = self.records@[id as int];
        entry.expose_count();
    }

    pub(super) closed spec fn epoch_at(&self, id: usize, epoch: EpochIdentity) -> bool {
        &&& epoch.index() == id
        &&& if id == FIRST_EPOCH {
            epoch.birth.is_none()
        } else {
            &&& epoch.birth.is_some()
            &&& id < self.epochs@.len()
            &&& self.epochs@[id as int].wf() && !self.epochs@[id as int].permanent()
            &&& self.epochs@[id as int].key() == epoch.key
            &&& self.epochs@[id as int].ref_count().key().3 == self.backing_id()
            &&& self.epochs@[id as int].ref_count().key().1 == self.backing_budget()
            &&& self.epochs@[id as int].ref_count().namespace() != self.backing_namespace()
            &&& self.epochs@[id as int].namespace() != self.backing_namespace()
            &&& self.free_epochs.wf() && self.free_epochs.anchor_budget().is_some()
            &&& (self.free_epochs.anchor_budget().unwrap().0, self.free_epochs.anchor_budget().unwrap().1)
                == (self.backing_budget(), self.epochs@.len() as int)
            &&& self.epochs@[id as int].ref_count().key().2 == self.epochs@.len()
            &&& self.free_epochs.inventory_namespace() > self.epochs@[id as int].namespace()
            &&& self.free_epochs.inventory_namespace() > self.epochs@[id as int].ref_count().namespace()
            &&& self.free_epochs.inventory_namespace() > self.backing_namespace()
            &&& self.free_epochs.keys().dom().contains(id as nat)
            &&& self.free_epochs.keys()[id as nat] == epoch.key
            &&& epoch.key.index == id && epoch.key.registry == self.free_epochs.start_id()
        }
    }

    pub(super) proof fn project_counted_epoch(&self, id: usize, epoch: EpochIdentity)
        requires self.epoch_at(id, epoch), id != FIRST_EPOCH,
        ensures
            id < self.epochs@.len(), self.epochs@[id as int].wf(), !self.epochs@[id as int].permanent(),
            self.epochs@[id as int].key() == epoch.key,
            epoch.birth.is_some(), epoch.index() == id,
            self.free_epochs.keys().get(id as nat) == Some(epoch.key),
            self.epochs@[id as int].ref_count().key().3 == self.backing_id(),
            self.epochs@[id as int].ref_count().key().1 == self.backing_budget(),
            self.epochs@[id as int].ref_count().namespace() != self.backing_namespace(),
            self.epochs@[id as int].namespace() != self.backing_namespace(),
    {
    }

    pub(super) proof fn project_epoch_identity(&self, id: usize, epoch: EpochIdentity)
        requires self.epoch_at(id, epoch),
        ensures epoch.index() == id, epoch.birth.is_some() == (id != FIRST_EPOCH),
    {}

    pub(super) proof fn permanent_epoch_at(&self, epoch: EpochIdentity)
        requires epoch.birth.is_none(),
        ensures self.epoch_at(FIRST_EPOCH, epoch),
    {
    }

    pub(super) proof fn published_epoch_at(
        &self, tracked ready: &super::trusted::BankedReady, tracked units: &ReferenceUnits,
    )
        requires
            self.epoch_storage_started(*ready),
            units.epoch_registered(self.free_epochs.start_id()),
        ensures self.epoch_at(units.publication.value().epoch.index(), units.publication.value().epoch),
    {
        let epoch = units.publication.value().epoch;
        if epoch.birth.is_some() {
            let tracked registered = units.epoch_directory.tracked_borrow();
            let tracked canonical = ready.borrow_epochs();
            self.epoch_allocation_range(*ready);
            registered.agree(canonical);
            self.confirm_counted_epoch_at(*ready, epoch);
        }
    }

    pub(super) proof fn confirm_counted_epoch_at(
        &self, ready: super::trusted::BankedReady, epoch: EpochIdentity,
    )
        requires
            self.epoch_storage_started(ready), epoch.birth.is_some(), epoch.index() != FIRST_EPOCH,
            self.free_epochs.keys().get(epoch.index() as nat) == Some(epoch.key),
        ensures
            self.epoch_at(epoch.index(), epoch),
            epoch.key.budget == (self.backing_budget(), self.epochs@.len() as int),
    {
        self.epoch_allocation_entry(ready, epoch.index());
    }

    pub(super) proof fn confirm_direct_pop_charge(
        &self, ready: BankedReady, id: usize, epoch: EpochIdentity, charge: Option<epoch_charges::slots>,
    )
        requires
            self.epoch_storage_started(ready), self.epoch_at(id, epoch),
            charge.is_some() == (id != FIRST_EPOCH),
            charge.is_some() ==> {
                let right = charge.unwrap();
                &&& right.instance_id() == self.backing_budget()
                &&& self.records@.len() <= right.element() < self.epochs@.len()
            },
        ensures self.epoch_charge(id, charge),
    {
        if id != FIRST_EPOCH {
            self.epoch_allocation_entry(ready, id);
        }
    }

    pub(super) closed spec fn epoch_charge(&self, id: usize, charge: Option<epoch_charges::slots>) -> bool {
        &&& charge.is_some() == (id != FIRST_EPOCH)
        &&& charge.is_some() ==> {
            &&& id < self.epochs@.len()
            &&& self.epochs@[id as int].ref_count().accepts(charge.unwrap())
        }
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
use super::trusted::SlotActorPermits;
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{InitialHeadActors, RosterStartup};
#[cfg(verus_keep_ghost)]
use super::trusted::startup::{BankedInitial, BankedReady};

#[verus_verify]
impl BankedLifo {
    #[verus_spec(result =>
        ensures
            result.is_ok() == Self::storage_fits(capacity),
            result.is_ok() ==> {
                let (size, records, epochs) = result.unwrap();
                &&& size == capacity
                &&& records == 2 * (capacity as int)
                &&& epochs == 3 * (capacity as int) && epochs < usize::MAX - 1
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::pool) fn checked_lengths(
        capacity: u32,
    ) -> Result<(usize, usize, usize), StorageError> {
        let size = capacity as usize;
        if size as u128 != capacity as u128 || size > (FIRST_EPOCH - 1) / 3 {
            return Err(StorageError);
        }
        let records = size * 2;
        let epochs = size * 3;
        if !Self::array_fits::<NextLink>(size)
            || !Self::array_fits::<Record>(records)
            || !Self::array_fits::<Epoch>(epochs)
            || !Self::array_fits::<FreeWord>(words_for(records))
            || !Self::array_fits::<FreeWord>(words_for(epochs))
        {
            return Err(StorageError);
        }
        Ok((size, records, epochs))
    }

    #[verus_spec(result =>
        with Ghost(record_ns): Ghost<(int, int, int, int)>, Ghost(epoch_ns): Ghost<(int, int, int)>,
            Ghost(link_ns): Ghost<int>, Ghost(debt_ns): Ghost<int>, Ghost(head_count): Ghost<nat>, Tracked(initial): Tracked<ViewSeen>
            -> built: Tracked<(ViewSeen, Option<BankedInitial>)>
        requires
            capacity < u32::MAX,
            record_ns.0 != record_ns.1, record_ns.0 != record_ns.2, record_ns.1 != record_ns.2,
            epoch_ns.0 != epoch_ns.1,
        ensures
            built@.0@.contains(initial@), built@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let initial = built@.1.unwrap();
                &&& result.unwrap().prepared(initial, built@.0@, record_ns, epoch_ns, link_ns, capacity, full)
                &&& result.unwrap().head_input(initial.owners(), built@.0@, link_ns, full)
                &&& result.unwrap().capacity() == capacity
                &&& result.unwrap().debt_namespace() == debt_ns
                &&& result.unwrap().slot_head_count() == head_count
                &&& result.unwrap().owns_debt_registry()
                &&& Self::storage_fits(capacity)
            },
    )]
    pub(in crate::pool) fn new(capacity: u32, full: bool) -> Result<Self, StorageError> {
        let (_, records, epochs) = match Self::checked_lengths(capacity) {
            Ok(lengths) => lengths,
            Err(error) => {
                return {
                    proof_decl! { let tracked refused = (initial, None::<BankedInitial>); }
                    proof_with! { |= Tracked(refused) }
                    Err(error)
                };
            }
        };
        proof_decl! { let tracked built; }
        let lifo = {
            proof_with! { Ghost(record_ns), Ghost(epoch_ns), Ghost(link_ns), Ghost(debt_ns), Ghost(head_count), Tracked(initial) => Tracked(built) }
            Self::allocate(capacity, full, records, epochs)
        };
        proof_with! { |= Tracked(built) }
        lifo
    }

    #[verus_spec(result =>
        with Ghost(record_ns): Ghost<(int, int, int, int)>, Ghost(epoch_ns): Ghost<(int, int, int)>,
            Ghost(link_ns): Ghost<int>, Ghost(debt_ns): Ghost<int>, Ghost(head_count): Ghost<nat>, Tracked(initial): Tracked<ViewSeen>
            -> built: Tracked<(ViewSeen, Option<BankedInitial>)>
        requires
            capacity < u32::MAX, 2 * (capacity as int) + 1 < usize::MAX,
            record_count == 2 * (capacity as int), epoch_count == 3 * (capacity as int),
            epoch_count < FIRST_EPOCH && epoch_count <= u64::MAX,
            record_ns.0 != record_ns.1, record_ns.0 != record_ns.2, record_ns.1 != record_ns.2,
            epoch_ns.0 != epoch_ns.1,
        ensures
            built@.0@.contains(initial@), built@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let initial = built@.1.unwrap();
                &&& result.unwrap().prepared(initial, built@.0@, record_ns, epoch_ns, link_ns, capacity, full)
                &&& result.unwrap().head_input(initial.owners(), built@.0@, link_ns, full)
                &&& result.unwrap().capacity() == capacity
                &&& result.unwrap().debt_namespace() == debt_ns
                &&& result.unwrap().slot_head_count() == head_count
                &&& result.unwrap().owns_debt_registry()
            },
    )]
    fn allocate(
        capacity: u32,
        full: bool,
        record_count: usize,
        epoch_count: usize,
    ) -> Result<Self, StorageError> {
        proof_decl! {
            let tracked (Tracked(budget), Tracked(mut charges)) = epoch_charges::Instance::new(epoch_count as int);
            let tracked (Tracked(catalog), Tracked(actors), Tracked(raw_rights), Tracked(parked), Tracked(heads), Tracked(raw_census)) =
                SlotActorCatalog::new(capacity, head_count);
            let tracked backing = BackingPred::initialize(budget.id(), super::trusted::startup::backing_namespace(record_ns, epoch_ns),
                catalog.clone(), raw_census);
            let tracked head_start = RosterStartup::new(heads, parked, catalog);
            let tracked (Tracked(epoch_ids), Tracked(epoch_unstarted), _) = IdStart::Instance::new();
            let tracked epoch_permit = epoch_unstarted.tracked_unwrap();
            let ghost epoch_registry = epoch_ids.id();
            let tracked recorded;
        }
        let record_allocation = {
            proof_with! { Ghost(record_ns.0), Ghost(record_ns.1), Ghost(record_ns.2), Ghost(record_ns.3),
            Tracked(initial), Ghost(epoch_count as int), Ghost(backing.constant().1), Ghost((catalog.id(), capacity)), Ghost(epoch_registry), Tracked(&mut charges) => Tracked(recorded) }
            Record::allocate(record_count)
        };
        if record_allocation.is_err() {
            return {
                proof_decl! { let tracked failure = (recorded.0, None::<BankedInitial>); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let (records, free_records) = record_allocation.unwrap();
        proof_decl! { let tracked epochs_ready; }
        let epoch_allocation = {
            proof_with! { Ghost(epoch_ns.0), Ghost(epoch_ns.1), Ghost(budget.id()), Ghost(epoch_ns.2), Ghost(backing.constant().1),
            Tracked(recorded.0), Tracked(epoch_ids), Tracked(epoch_permit),
            Ghost(super::trusted::startup::epoch_inventory_namespace(record_ns, epoch_ns)) => Tracked(epochs_ready) }
            Epoch::allocate(epoch_count)
        };
        if epoch_allocation.is_err() {
            return {
                proof_decl! { let tracked failure = (epochs_ready.0, None::<BankedInitial>); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let (epochs, free_epochs) = epoch_allocation.unwrap();
        let encoding = Encoding::new(capacity);
        proof_decl! { let tracked assembled; }
        let linked = {
            proof_with! { Tracked(epochs_ready.0), Ghost(link_ns) => Tracked(assembled) }
            NextLink::allocate(capacity, full)
        };
        if linked.is_none() {
            return {
                proof_decl! { let tracked failure = (assembled.1, None::<BankedInitial>); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let links = linked.unwrap();
        proof_decl! {
            let tracked debts = DebtCustody::initialize(free_records.start_id(), debt_ns);
        }
        let lifo = verus_exec_expr! { Self {
            encoding,
            free_records,
            free_epochs,
            records,
            epochs,
            links,
            slot_actors: Tracked(catalog),
            backing: Tracked(backing),
            debt_custody: Tracked(debts),
        } };
        proof_decl! {
            let tracked built = BankedInitial {
                head_start, owners: assembled.0, actors: (actors, raw_rights), charges, record_start: recorded.1.tracked_unwrap(),
                epoch_start: epochs_ready.1.tracked_unwrap(),
            };
            lifo.project_slot_head_count();
            lifo.confirm_fresh_slot_actors(built.actors, capacity);
            lifo.confirm_prepared(built, assembled.1@, record_ns, epoch_ns, link_ns, capacity, full);
        }
        proof_decl! { let tracked success = (assembled.1, Some(built)); }
        proof_with! { |= Tracked(success) }
        Ok(lifo)
    }

    #[verus_spec(head =>
        with Ghost(link_ns): Ghost<int>, Ghost(head_ns): Ghost<(int, int, int)>,
            Ghost(epoch_ns): Ghost<(int, int)>, Tracked(owners): Tracked<Map<nat, LinkOwner>>,
            Tracked(initial): Tracked<ViewSeen>, Ghost(ordinal): Ghost<nat>, Tracked(rosters): Tracked<&mut RosterStartup>,
            Tracked(actors): Tracked<Option<SlotActorPermits>>
            -> built: Tracked<(Map<nat, LinkOwner>, ViewSeen, Ghost<InitialHeadActors>)>
        requires self.head_input(owners, initial@, link_ns, full), epoch_ns.0 != epoch_ns.1,
            self.slot_actor_capacity() == self.capacity(), old(rosters).catalog() == self.slot_actor_id(),
            old(rosters).unbound(), old(rosters).pending().contains(ordinal), actors.is_some() == full,
            full ==> self.fresh_slot_actors(actors.unwrap()),
            self.backing_namespace() != epoch_ns.0, self.backing_namespace() != epoch_ns.1,
        ensures
            built@.1@.contains(initial@),
            head.links() == self.link_directory(),
            head.uses(self, link_ns),
            self.initial_loose_links(built@.0, built@.1@, full),
            if full {
                built@.0.dom().is_empty()
            } else {
                built@.0 == owners && self.head_input(built@.0, built@.1@, link_ns, false)
            },
            head.started(self, built@.1@, owners, link_ns, head_ns, epoch_ns, full),
            final(rosters).unbound(), final(rosters).catalog() == self.slot_actor_id(),
            final(rosters).pending() == old(rosters).pending().remove(ordinal),
            head.actor_ordinal() == ordinal,
            built@.2@.bound(self.slot_actor_id(), ordinal, head.selector_identity().1,
                if full { self.capacity() as nat } else { 0nat }),
            built@.2@.members() == if full { Set::<nat>::range(0, self.capacity() as nat) } else { Set::<nat>::empty() },
    )]
    pub(in crate::pool) fn head(&self, full: bool) -> LifoHead {
        let slot = if full && !self.links.is_empty() {
            0
        } else {
            END
        };
        proof_decl! {
            let ghost capacity = self.encoding.capacity();
            let ghost directory = initial_directory(self.links@, owners.dom());
            range_set_properties(0nat, self.links@.len());
            assert(owners.dom() =~= Set::<nat>::range(0, self.links@.len()));
            let tracked (chain, remaining) =
                OwnedChain::from_initial_links(self.links@, owners, initial@, capacity, full, link_ns);
            assert(top(chain.order) == slot);
            let ghost unused = arbitrary::<InstanceId>();
            let tracked epoch_ready;
        }
        let initial_epoch = {
            proof_with! { Ghost(epoch_ns.0), Ghost(epoch_ns.1), Ghost(self.backing_budget()), Ghost(0int), Ghost(self.backing_id()), Ghost(true),
            Ghost(unused), Ghost(FIRST_EPOCH), Ghost((directory, capacity)), Tracked(initial) => Tracked(epoch_ready) }
            Epoch::new()
        };
        proof_decl! {
            let tracked pending = epoch_ready.2.tracked_unwrap();
            let ghost inline = EpochRegistration { identity: pending.epoch(), presence: initial_epoch.presence_id(), reset_at: initial_epoch.access_reset(EpochAccess::Permanent).cursor.last, cursor_point: initial_epoch.access_reset(EpochAccess::Permanent).cursor.point, inline_reset: Some(initial_epoch.access_reset(EpochAccess::Permanent)), pending: pending.instance(), domain: pending.domain() };
            let tracked ready_view = epoch_ready.1;
            let tracked fast_ready;
            chain.preserve_view(directory, initial@, ready_view@);
            let tracked catalog = self.slot_actor_catalog();
            if actors.is_some() {
                self.project_fresh_permits(actors.unwrap());
            }
        }
        let fast = {
            proof_with! { Ghost((self.free_records.start_id(), self.free_records.keys())), Ghost(capacity), Ghost(head_ns), Ghost(directory),
            Ghost(inline), Ghost(self.backing_id()), Ghost(self.debt_id()), Ghost(self.free_epochs.keys()), Tracked(pending), Tracked(chain), Tracked(ready_view),
            Ghost(ordinal), Tracked(catalog), Tracked(rosters), Tracked(actors) => Tracked(fast_ready) }
            FastHead::new(slot)
        };
        proof! {
            initial_epoch.forward_initial(ready_view@, fast_ready.0@);
        }
        proof_decl! {
            if !full {
                keep_initialized_links_in_view(self.links@, remaining, initial@, fast_ready.0@, capacity, false, link_ns);
                assert forall|index: nat| #[trigger] remaining.dom().contains(index) implies
                    owns_write(self.link_directory(), index, remaining[index], fast_ready.0@) by {
                    let link = self.links@[index as int];
                    assert(link.current_write_seen(remaining[index], fast_ready.0@));
                    assert(self.link_directory()[index] == (link.loc(), link.history_id()));
                }
            }
            let tracked built = (remaining, fast_ready.0, fast_ready.1);
        }
        proof_with! { |= Tracked(built) }
        LifoHead {
            fast,
            initial_epoch,
        }
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Ghost(link_ns): Ghost<int> -> ready: Tracked<CohortReady>
        requires head.uses(self, link_ns), tag(tagged) == COHORT, head.fast.tagged.observes(tagged, stamp, old(vs)@),
        ensures final(vs)@.contains(old(vs)@), ready@.instance_id() == head.fast.tagged.history_id(),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches cohort readiness to the unit return"
    )]
    pub(super) fn prepare_cohort(&self, head: &LifoHead, tagged: u64) {
        proof_decl! {
            let tracked ready;
            assert(describes_links(head.fast.tagged.directory(), self.links@)) by {
                assert forall|slot: nat| slot < self.links@.len() implies
                    head.fast.tagged.directory().dom().contains(slot)
                    && #[trigger] head.fast.tagged.directory()[slot] == (self.links@[slot as int].loc(), self.links@[slot as int].history_id()) by {
                    assert(self.link_directory().dom() == Set::<nat>::range(0, self.links@.len()));
                }
            }
            assert forall|slot: nat| #[trigger] head.fast.tagged.directory().dom().contains(slot)
                implies slot < self.links@.len() by {
                assert(self.link_directory().dom() == Set::<nat>::range(0, self.links@.len()));
            }
        }
        proof_with! { Tracked(vs), Tracked(stamp), Ghost(link_ns) => Tracked(ready) }
        head.fast
            .tagged
            .prepare_cohort(&self.encoding, &self.links, tagged);
        proof_with! { |= Tracked(ready) }
        ()
    }

    #[verus_spec(empty =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>
            -> witness: Ghost<AvailabilityObservation>
        requires head.uses(self, link_ns),
        ensures
            final(vs)@.contains(old(vs)@),
            head.witnessed_emptiness(self, empty, old(vs)@, final(vs)@, witness@),
    )]
    pub(in crate::pool) fn is_empty(&self, head: &LifoHead) -> bool {
        proof_decl! { let ghost invoked = vs@; let tracked observed; }
        let tagged = {
            proof_with! { Tracked(&mut *vs) => Tracked(observed) }
            head.fast.tagged.sample()
        };
        proof_decl! { let ghost sample_view = vs@; let ghost sampled = observed; }
        if (tagged >> 32) as u32 != COHORT {
            proof! {
                observed.bound_to_invocation(head.fast.tagged.loc(), head.fast.tagged.history_id(),
                    tagged, invoked, invoked, sample_view, vs@);
            }
            proof_decl! { let ghost witness = AvailabilityObservation { tagged, selector: sampled, selector_exit: sample_view, cohort: None }; }
            return {
                proof_with! { |= Ghost(witness) }
                tagged as u32 == END
            };
        }
        proof_decl! { let tracked ready; }
        proof_with! { Tracked(&mut *vs), Tracked(observed.stamp), Ghost(link_ns) => Tracked(ready) }
        self.prepare_cohort(head, tagged);
        proof_decl! { let ghost before = vs@; let tracked evidence; }
        let word = {
            proof_with! { Tracked(&mut *vs), Tracked(&ready), Tracked(None), Tracked(None), Ghost(arbitrary()), Tracked(None) => Tracked(evidence) }
            head.fast.tagged.current()
        };
        let (available, _id) = self.encoding.unpack(word);
        proof! {
            sampled.bound_to_invocation(head.fast.tagged.loc(), head.fast.tagged.history_id(),
                tagged, invoked, invoked, sample_view, vs@);
        }
        proof_decl! {
            let ghost cohort = CohortAvailability {
                word, available, record: _id, entered: before, before: evidence.before, after: evidence.after, event: evidence.event,
            };
            let ghost witness = AvailabilityObservation { tagged, selector: sampled, selector_exit: sample_view, cohort: Some(cohort) };
        }
        proof_with! { |= Ghost(witness) }
        available == 0
    }

    #[inline]
    #[verus_spec(next =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(owner): Tracked<&LinkOwner>
            -> read: Ghost<(AtomicPointsTo<u32>, LoadData)>
        requires self.successor_input(slot, *owner, old(view)@),
        ensures
            final(view)@.contains(old(view)@), next == owner.write.value().successor,
            read@.0.loc() == owner.point.loc(), read@.1.timestamp == owner.write.value().at,
            read@.1.order == Ordering::Relaxed,
            load_relaxed(read@.0, old(view)@, final(view)@, next, read@.1.timestamp, read@.1.message_view),
        no_unwind
    )]
    pub(in crate::pool) fn successor(&self, slot: u32) -> u32 {
        let link = &self.links[slot as usize];
        proof_decl! {
            let tracked seen;
            let ghost before = view@;
            assert(self.link_directory()[slot as nat] == (link.loc(), link.history_id()));
        }
        let next = {
            proof_with! { Tracked(view) => Tracked(seen) }
            link.load()
        };
        proof_decl! {
            owner.point.get_timestamp_loc(seen.point, before);
            matches_publication(owner, &seen, before);
            let ghost read = (seen.point, seen.load);
        }
        proof_with! { |= Ghost(read) }
        next
    }

    #[inline]
    #[verus_spec(slot =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<&MarkObservation>,
            Tracked(reference): Tracked<&CohortRoots::messages>, Tracked(access): Tracked<&RecordSupport>,
            Ghost(available): Ghost<u32>, Ghost(amount): Ghost<u64>, Ghost(link_ns): Ghost<int>
            -> read: Ghost<(Option<AtomicPointsTo<u64>>, Option<AtomicPointsTo<u32>>, LoadData)>
        requires
            head.uses(self, link_ns), id != self.encoding.empty_id(),
            reference.instance_id() == head.fast.tagged.record_log_id(),
            reference.value().describes(cohort_encoding(self.capacity()), self.free_records.start_id(), (available, id)),
            reference.value().tip_describes(cohort_encoding(self.capacity()), (self.link_directory(), self.capacity()), (available, id)),
            if id == FIRST_EPOCH {
                tag(stamp.element().1.word) == COHORT && head.fast.tagged.observes(stamp.element().1.word, *stamp, old(vs)@)
            } else {
                let record = self.records@[id as int];
                &&& self.record_at(id)
                &&& self.backing_namespace() != record.namespace()
                &&& self.backing_namespace() != record.ref_count().namespace()
                &&& access.snapshot().is_some() && access.for_registry(self.backing_id())
                &&& access.snapshot().unwrap().acquired(record.ref_count(), old(vs)@, amount)
                &&& Some(access.snapshot().unwrap().publication.value()) == reference.value().publication
                &&& Some((access.snapshot().unwrap().publication.instance_id(), access.snapshot().unwrap().birth)) == reference.value().identity
            },
        ensures
            final(vs)@.contains(old(vs)@), slot < self.capacity(), slot == reference.value().tip.0,
            if id == FIRST_EPOCH {
                let point = read@.0.unwrap();
                &&& read@.0.is_some() && read@.1.is_none()
                &&& point.loc() == head.fast.tagged.loc()
                &&& read@.2.timestamp >= stamp.element().1.revision && read@.2.order == Ordering::Acquire
                &&& load_acquire(point, old(vs)@, final(vs)@, stamp.element().1.word, read@.2.timestamp, read@.2.message_view)
            } else {
                let point = read@.1.unwrap();
                let written = reference.value().publication.unwrap().fields.slot;
                &&& read@.0.is_none() && read@.1.is_some()
                &&& point == written.point && point.loc() == self.records@[id as int].slot_loc()
                &&& read@.2.timestamp == written.last && read@.2.order == Ordering::Relaxed
                &&& load_relaxed(point, old(vs)@, final(vs)@, slot, read@.2.timestamp, read@.2.message_view)
            },
        no_unwind
    )]
    pub(super) fn record_slot(&self, head: &LifoHead, id: usize) -> u32 {
        if id == FIRST_EPOCH {
            proof_decl! { let ghost observed; }
            let slot = {
                proof_with! { Tracked(vs), Tracked(stamp), Tracked(reference) => Ghost(observed) }
                head.fast.tagged.inline_slot()
            };
            return {
                proof_decl! { let ghost read = (Some(observed.0), None, observed.1); }
                proof_with! { |= Ghost(read) }
                slot
            };
        }
        proof_decl! { let ghost observed; }
        let slot = {
            proof_with! { Tracked(vs), Tracked(access), Tracked(self.backing.borrow()), Ghost(amount) => Ghost(observed) }
            self.records[id].slot()
        };
        proof_decl! { let ghost read = (None, Some(observed.0), observed.1); }
        proof_with! { |= Ghost(read) }
        slot
    }

    #[verus_spec(id =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(held): Tracked<Option<&RecordSupport>>, Ghost(amount): Ghost<u64>
            -> received: Tracked<(Ghost<Option<(AtomicPointsTo<u64>, LoadData)>>, Option<&'a ReferenceCount>)>
        requires
            held.is_none() == (record == FIRST_EPOCH),
            held.is_some() ==> {
                &&& self.record_at(record)
                &&& held.unwrap().snapshot().is_some() && held.unwrap().for_registry(self.backing_id())
                &&& held.unwrap().snapshot().unwrap().acquired(self.records@[record as int].ref_count(), old(view)@, amount)
                &&& self.backing_namespace() != self.records@[record as int].namespace()
            },
        ensures
            final(view)@.contains(old(view)@), received@.0@.is_some() == held.is_some(),
            received@.1.is_some() == held.is_some(),
            received@.1.is_some() ==> received@.1.unwrap() == self.records@[record as int].ref_count(),
            if held.is_some() {
                let value = held.unwrap().snapshot().unwrap().publication.value();
                &&& id == value.epoch.index()
                &&& received@.0@.unwrap().0 == value.fields.epoch.point
                &&& received@.0@.unwrap().0.loc() == self.records@[record as int].epoch_loc()
                &&& received@.0@.unwrap().1.order == Ordering::Relaxed
                &&& received@.0@.unwrap().1.timestamp == value.fields.epoch.last
                &&& load_relaxed(received@.0@.unwrap().0, old(view)@, final(view)@, id as u64,
                    received@.0@.unwrap().1.timestamp, received@.0@.unwrap().1.message_view)
            } else { id == FIRST_EPOCH && final(view)@ == old(view)@ },
        no_unwind
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof receipt borrows the record counter"
    )]
    pub(super) fn record_epoch<'a>(&'a self, record: usize) -> usize {
        if record == FIRST_EPOCH {
            return {
                proof_with! { |= Tracked((Ghost(None), None)) }
                FIRST_EPOCH
            };
        }
        let entry = &self.records[record];
        proof_decl! { let ghost observed; let tracked pin = held.tracked_unwrap(); }
        let epoch = {
            proof_with! { Tracked(view), Tracked(EpochRead::Live(pin, self.backing.borrow())), Ghost(amount) => Ghost(observed) }
            entry.epoch()
        };
        proof_decl! { let tracked receipt = (Ghost(Some(observed)), Some(entry.borrow_count())); }
        proof_with! { |= Tracked(receipt) }
        epoch as usize
    }

    #[inline]
    #[verus_spec(result =>
        requires id == FIRST_EPOCH || id < self.epochs@.len(),
        ensures
            id == FIRST_EPOCH ==> result == &head.initial_epoch,
            id != FIRST_EPOCH ==> *result == self.epochs@[id as int],
        no_unwind
    )]
    pub(super) fn epoch<'h>(&'h self, head: &'h LifoHead, id: usize) -> &'h Epoch {
        if id == FIRST_EPOCH {
            &head.initial_epoch
        } else {
            &self.epochs[id]
        }
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(origin): Tracked<&RetainOrigin>,
            Tracked(charge): Tracked<Option<epoch_charges::slots>>, Tracked(epochs): Tracked<Option<&IdStart::ready>>
            -> retained: Tracked<EpochLifetime>
        requires
            self.epoch_at(id, origin.identity()), self.epoch_charge(id, charge), origin.seen(self.backing_id(), old(vs)@),
            id != FIRST_EPOCH ==> epochs.is_some() && self.free_epochs.started(*epochs.unwrap()),
            origin.record_namespace().is_some() ==> {
                &&& id != FIRST_EPOCH
                &&& origin.record_namespace().unwrap() != self.backing_namespace()
                &&& origin.record_namespace().unwrap() != self.epochs@[id as int].ref_count().namespace()
                &&& origin.record_namespace().unwrap() != self.free_epochs.inventory_namespace()
            },
        ensures
            final(vs)@.contains(old(vs)@), retained@.seen(final(vs)@), retained@.identity() == origin.identity(),
            retained@.reset() == origin.reset(), retained@.idle(), origin.seen(self.backing_id(), final(vs)@),
            retained@.backing() == if id == FIRST_EPOCH { None } else { Some(self.backing_id()) },
            retained@.charge() == if charge.is_some() { Some(charge.unwrap().element()) } else { None },
            match *origin {
                RetainOrigin::Record(source, _, _) =>
                    retained@.charge().is_some() && retained@.charge().unwrap() != source.key().index as int,
                RetainOrigin::Lifetime(_) => true,
            },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain_epoch(&self, id: usize) {
        proof_decl! { let tracked retained; }
        if id != FIRST_EPOCH {
            let epoch = &self.epochs[id];
            proof_decl! {
                let tracked incoming = charge.tracked_unwrap();
                let tracked epochs = epochs.tracked_unwrap();
                let tracked bitmap = self.free_epochs.inventory();
                let tracked incremented;
            }
            proof_with! { Tracked(vs), Tracked(origin), Tracked(incoming), Tracked(self.backing.borrow()),
            Tracked(bitmap), Tracked(epochs) => Tracked(incremented) }
            epoch.count().retain();
            proof! { retained = EpochLifetime::counted(incremented.0, epoch.key(), vs@); }
            return {
                proof_with! { |= Tracked(retained) }
                ()
            };
        }
        proof! { retained = origin.clone_inline(self.backing_id(), vs@); }
        proof_with! { |= Tracked(retained) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(inline): Tracked<Option<&EpochLifetime>>,
            Tracked(member): Tracked<MemberHandle>, Tracked(charge): Tracked<Option<epoch_charges::slots>>,
            Tracked(epochs): Tracked<Option<&IdStart::ready>> -> retained: Tracked<(EpochLifetime, Option<ReferenceUnits>, MemberHandle)>
        requires
            member.instance_id() == self.backing_id(), self.epoch_at(id, member.key().epoch),
            self.epoch_charge(id, charge), inline.is_some() == (id == FIRST_EPOCH),
            id != FIRST_EPOCH ==> epochs.is_some() && self.free_epochs.started(*epochs.unwrap()),
            member.value().record().is_some() == (record != FIRST_EPOCH),
            inline.is_some() ==> inline.unwrap().seen(old(vs)@) && inline.unwrap().identity() == member.key().epoch,
            if record == FIRST_EPOCH {
                id == FIRST_EPOCH && member.value() == MemberMode::Direct(None)
            } else {
                &&& self.record_at(record)
                &&& member.value().record().unwrap().acquired(self.records@[record as int].ref_count(), old(vs)@, 1)
                &&& member.value().record().unwrap().publication.value().epoch == member.key().epoch
                &&& if id == FIRST_EPOCH {
                    member.value().record().unwrap().publication.value().epoch_reset == inline.unwrap().reset()
                } else {
                    self.records@[record as int].ref_count().namespace() != self.epochs@[id as int].ref_count().namespace()
                }
            },
        ensures
            final(vs)@.contains(old(vs)@), retained@.0.seen(final(vs)@),
            retained@.0.identity() == member.key().epoch,
            retained@.0.backing() == if id == FIRST_EPOCH { None } else { Some(self.backing_id()) },
            retained@.0.charge() == if charge.is_some() { Some(charge.unwrap().element()) } else { None },
            retained@.0.reset() == if id == FIRST_EPOCH { inline.unwrap().reset() }
                else { member.value().record().unwrap().publication.value().epoch_reset },
            retained@.1 == member.value().record(),
            retained@.1.is_some() ==> retained@.1.unwrap().acquired(self.records@[record as int].ref_count(), final(vs)@, 1),
            retained@.2.key() == member.key(), retained@.2.instance_id() == member.instance_id(),
            retained@.2.value() == MemberMode::Direct(if id == FIRST_EPOCH { None } else { Some(retained@.0.pin().unwrap().charge_key()) }),
            id != FIRST_EPOCH ==> retained@.0.pin().unwrap().permit.is_none(),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain_epoch_from_record(&self, record: usize, id: usize) {
        if id == FIRST_EPOCH {
            proof_decl! {
                let tracked credit = create_open_invariant_credit();
                let tracked retained;
            }
            proof! {
                let tracked inline = inline.tracked_unwrap().clone_inline(vs@);
                if member.value().record().is_some() {
                    let tracked backing = self.backing.borrow();
                    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        let tracked (unit, promoted) = BackingPred::move_to_direct(&mut registered, member, None);
                        retained = (inline, Some(unit), promoted);
                    });
                } else {
                    retained = (inline, None, member);
                }
            }
            return {
                proof_with! { |= Tracked(retained) }
                ()
            };
        }
        let snapshot = &self.records[record];
        let epoch = &self.epochs[id];
        proof_decl! {
            let tracked charge = charge.tracked_unwrap();
            let tracked epochs = epochs.tracked_unwrap();
            let tracked bitmap = self.free_epochs.inventory();
            let tracked retained;
        }
        proof_with! { Tracked(vs), Tracked(member), Tracked(charge), Tracked(self.backing.borrow()),
        Tracked(bitmap), Tracked(epochs) => Tracked(retained) }
        epoch.count().retain_from_record(snapshot.count());
        proof_decl! { let tracked lifetime = (retained.0, Some(retained.2), retained.3); }
        proof_with! { |= Tracked(lifetime) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lifetime): Tracked<EpochLifetime>,
            Tracked(ready): Tracked<&IdStart::ready> -> retired: Tracked<Option<EpochRetirement>>
        requires
            lifetime.seen(old(vs)@), lifetime.idle(), self.epoch_at(id, lifetime.identity()),
            lifetime.backing() == if id == FIRST_EPOCH { None } else { Some(self.backing_id()) },
            self.free_epochs.started(*ready),
        ensures
            final(vs)@.contains(old(vs)@), retired@.is_some() == (id != FIRST_EPOCH),
            retired@.is_some() ==> {
                let receipt = retired@.unwrap();
                &&& receipt.matches(lifetime.identity(), lifetime.charge().unwrap())
                &&& receipt.origin() == lifetime.pin().unwrap().origin
                &&& EpochRetirement::returned_occupation(receipt.origin(), receipt.returned_slot())
                &&& receipt.witnessed(lifetime.identity().key.refs.0, &self.free_epochs, id, old(vs)@, final(vs)@)
            },
            self.epoch_charge(id, if retired@.is_some() { Some(retired@.unwrap().charge()) } else { None }),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retired pin to the unit return"
    )]
    pub(super) fn release_epoch(&self, id: usize) {
        if id == FIRST_EPOCH {
            return {
                proof_with! { |= Tracked(None) }
                ()
            };
        }
        let epoch = &self.epochs[id];
        proof_decl! {
            epoch.count_budget();
            let tracked pin = lifetime.into_pin(vs@);
            let tracked retired;
        }
        proof_with! { Tracked(vs), Tracked(pin), Tracked(ready), Tracked(self.backing.borrow()) => Tracked(retired) }
        epoch.release_pin(&self.free_epochs, id);
        proof_with! { |= Tracked(Some(retired)) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(vacant): Tracked<VacantRecord>,
            Tracked(ready): Tracked<&IdStart::ready>, Tracked(bit): Tracked<IdLease>,
            Tracked(origin): Tracked<&RetainOrigin>, Tracked(epochs): Tracked<Option<&IdStart::ready>>
            -> published: Tracked<(RootBudget, Ghost<(FieldWrites, FieldState)>, RootPublication, DebtDraft)>
        requires
            self.record_at(id), available <= self.capacity(), vacant.ready_at(self.records@[id as int].key(), old(vs)@),
            self.free_records.started(*ready), self.free_records.owns(id, bit),
            self.epoch_at(epoch, origin.identity()), origin.seen(self.backing_id(), old(vs)@),
            epoch != FIRST_EPOCH ==> epochs.is_some() && self.free_epochs.started(*epochs.unwrap()),
            origin.record_namespace().is_some() ==> {
                &&& epoch != FIRST_EPOCH
                &&& origin.record_namespace().unwrap() != self.backing_namespace()
                &&& origin.record_namespace().unwrap() != self.epochs@[epoch as int].ref_count().namespace()
                &&& origin.record_namespace().unwrap() != self.free_epochs.inventory_namespace()
            },
            epoch != FIRST_EPOCH ==> origin.identity().key.budget == self.records@[id as int].key().budget,
        ensures
            final(vs)@.contains(old(vs)@), origin.seen(self.backing_id(), final(vs)@),
            published@.2.instance_id() == self.records@[id as int].ref_count().id(),
            published@.2.value().binding.key == self.records@[id as int].key(),
            published@.2.value().initial_references() == available as nat + 1,
            published@.2.value().binding.occupation == bit.occupation_id(),
            published@.2.value().binding.matches(&self.free_records, id),
            published@.2.value().view == final(vs)@,
            published@.3.instance_id() == published@.2.instance_id(),
            published@.3.key() == published@.2.key(),
            published@.3.value() == published@.2.value(),
            published@.0.describes(published@.2.value(), published@.2.key(), self.backing_id(), available, final(vs)@),
            published@.2.value().epoch == origin.identity(),
            published@.2.value().epoch_reset == origin.reset(),
            match *origin {
                RetainOrigin::Record(source, _, _) => id != source.key().index,
                RetainOrigin::Lifetime(_) => true,
            },
            published@.2.value().epoch_backing == if epoch == FIRST_EPOCH { None } else { Some(self.backing_id()) },
            published@.2.value().fields == published@.1@.1,
            published@.1@.0.current(published@.1@.1),
            published@.1@.0.published(&self.records@[id as int], old(vs)@,
                published@.2.value().view, slot, available, epoch, debt),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the published record to the unit return"
    )]
    pub(super) fn write_record(
        &self,
        id: usize,
        slot: u32,
        epoch: usize,
        available: u32,
        debt: usize,
    ) {
        let record = &self.records[id];
        proof_decl! {
            self.project_record_at(id);
            let ghost entered = vs@;
            let tracked lifetime;
            let tracked published;
            let tracked mut vacant = vacant;
            let tracked fixed = vacant.take_charge(record.key(), entered);
            let tracked (charge, inline_charge) =
                if epoch == FIRST_EPOCH { (None, Some(fixed)) } else { (Some(fixed), None) };
        }
        proof_with! { Tracked(&mut *vs), Tracked(origin), Tracked(charge), Tracked(epochs) => Tracked(lifetime) }
        self.retain_epoch(epoch);
        proof_decl! {
            let ghost retained = vs@;
            vacant.forward_fields(record.key(), entered, retained);
        }
        proof_with! { Tracked(vs), Tracked(vacant), Tracked(ready), Tracked(bit), Ghost(&self.free_records), Ghost(id),
        Tracked(lifetime), Tracked(inline_charge), Tracked(self.backing.borrow()) => Tracked(published) }
        record.write(slot, epoch, available, debt);
        proof! {
            origin.forward(self.backing_id(), retained, vs@);
            let writes = published.1@.0;
            writes.slot.0.get_timestamp_monotonic(retained, entered);
            writes.birth.0.get_timestamp_monotonic(retained, entered);
            writes.epoch.0.get_timestamp_monotonic(retained, entered);
            writes.debt.0.get_timestamp_monotonic(retained, entered);
        }
        proof_with! { |= Tracked(published) }
        ()
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<RecordSupport>,
            Ghost(amount): Ghost<u64>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>
            -> result: Tracked<(RecordSupport, Ghost<DebtSettlement>)>
        requires
            self.debt_settlement_input(id, held, amount, commit, old(vs)@),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
        ensures
            final(vs)@.contains(old(vs)@),
            id == FIRST_EPOCH ==> result@.0 == held,
            result@.0.snapshot().is_some() == held.snapshot().is_some(),
            result@.0.for_registry(self.backing_id()),
            result@.0.member.is_some() == held.member.is_some(),
            result@.0.member.is_some() ==> result@.0.member.unwrap().key() == held.member.unwrap().key(),
            result@.0.snapshot().is_some() ==> {
                let units = result@.0.snapshot().unwrap();
                &&& units.acquired(self.records@[id as int].ref_count(), final(vs)@, amount)
                &&& units.publication == held.snapshot().unwrap().publication && units.birth == held.snapshot().unwrap().birth
                &&& held.snapshot().unwrap().ordinary() ==> units.ordinary()
                &&& amount == 1 ==> units.raw_actor() == held.snapshot().unwrap().raw_actor()
            },
            result@.1@.subject == if held.snapshot().is_some() {
                let units = held.snapshot().unwrap();
                Some(((units.publication.instance_id(), units.birth), units.publication.value()))
            } else { None },
            result@.1@.checked.is_some() == (id != FIRST_EPOCH),
            result@.1@.predecessor == if commit.is_some() {
                commit.unwrap().value().install.previous_origin
            } else { None },
            result@.1@.exchanged.is_some() ==
                (result@.1@.checked.is_some() && result@.1@.checked.unwrap().2 != NO_DEBT as u64),
            result@.1@.checked.is_some() ==> {
                let (point, event, value, sampled) = result@.1@.checked.unwrap();
                let initial = held.snapshot().unwrap().publication.value().fields.debt;
                &&& initial.last <= event.timestamp
                &&& if initial.last == event.timestamp { value == initial.point.hist().value(initial.last) }
                    else { value == NO_DEBT as u64 }
                &&& point.loc() == self.records@[id as int].debt_loc() && event.order == Ordering::Relaxed
                &&& load_relaxed(point, old(vs)@, sampled, value, event.timestamp, event.message_view)
                &&& final(vs)@.contains(sampled)
                &&& if result@.1@.exchanged.is_some() {
                    let (before, after, paid, exchanged) = result@.1@.exchanged.unwrap();
                    let proof = commit.unwrap().value();
                    &&& paid.birth == held.snapshot().unwrap().birth && paid.record == proof.candidate.binding.key
                    &&& paid.record == self.records@[id as int].key()
                    &&& before.loc() == point.loc() && after.loc() == point.loc()
                    &&& paid.event.success_order == Ordering::AcqRel
                    &&& paid.event.failure_order.is_none() && paid.event.weak.is_none()
                    &&& before.hist().is_max_timestamp(paid.event.load_timestamp)
                    &&& after.hist().is_max_timestamp(paid.event.load_timestamp + 1)
                    &&& update_success(before, after, sampled, exchanged, paid.value, NO_DEBT as u64,
                        Ordering::AcqRel, paid.event)
                    &&& final(vs)@.contains(exchanged)
                    &&& result@.1@.birth_read.is_some() == (paid.value != NO_DEBT as u64)
                    &&& if result@.1@.birth_read.is_some() {
                        let (born_point, birth_event, birth, read_view) = result@.1@.birth_read.unwrap();
                        let written = proof.candidate.fields.birth;
                        &&& paid.value == proof.previous as u64 && paid.event.load_timestamp == initial.last
                        &&& born_point == written.point && born_point.loc() == self.records@[id as int].birth_loc()
                        &&& birth_event.order == Ordering::Relaxed && birth_event.timestamp == written.last
                        &&& load_relaxed(born_point, exchanged, read_view, birth, birth_event.timestamp, birth_event.message_view)
                        &&& proof.amount == birth as u64 + 1
                        &&& final(vs)@.contains(read_view)
                        &&& paid.value == FIRST_EPOCH as u64 ==> final(vs)@ == read_view
                    } else {
                        &&& paid.event.load_timestamp > initial.last
                        &&& final(vs)@ == exchanged
                    }
                    &&& result@.1@.decremented.is_some() ==
                        (paid.value != NO_DEBT as u64 && paid.value != FIRST_EPOCH as u64)
                    &&& if result@.1@.decremented.is_some() {
                        let (entered, decrement) = result@.1@.decremented.unwrap();
                        let predecessor = self.records@[paid.value as int].ref_count();
                        &&& result@.1@.birth_read.is_some()
                        &&& entered == result@.1@.birth_read.unwrap().3
                        &&& final(vs)@.contains(decrement.view)
                        &&& decrement.witnessed(predecessor, proof.amount, entered)
                        &&& Some(decrement.subject) == result@.1@.predecessor
                        &&& result@.1@.returned.is_some() == (decrement.before == proof.amount)
                        &&& result@.1@.returned.is_some() ==> {
                            let (returned, returned_view) = result@.1@.returned.unwrap();
                            &&& returned_view.contains(decrement.view)
                            &&& self.free_records.released(paid.value as usize, returned, returned_view, final(vs)@)
                        }
                    } else { result@.1@.returned.is_none() }
                } else {
                    &&& final(vs)@ == sampled
                    &&& result@.1@.birth_read.is_none()
                    &&& result@.1@.decremented.is_none()
                    &&& result@.1@.returned.is_none()
                }
            },
            id == FIRST_EPOCH ==> {
                &&& final(vs)@ == old(vs)@
                &&& result@.1@.birth_read.is_none()
                &&& result@.1@.decremented.is_none()
                &&& result@.1@.returned.is_none()
            },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the original record lifetime on the unit result"
    )]
    pub(super) fn settle_debt(&self, id: usize) {
        if id == FIRST_EPOCH {
            return {
                proof_decl! { let ghost receipt = DebtSettlement {
                    subject: None, checked: None, exchanged: None, birth_read: None,
                    predecessor: None, decremented: None, returned: None,
                }; }
                proof_with! { |= Tracked((held, Ghost(receipt))) }
                ()
            };
        }
        let record = &self.records[id];
        proof_decl! {
            let tracked original = held;
            let ghost units = original.snapshot().unwrap();
            let ghost subject = Some(((units.publication.instance_id(), units.birth), units.publication.value()));
            let ghost predecessor = if commit.is_some() { commit.unwrap().value().install.previous_origin } else { None };
            let tracked checked;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(&original), Tracked(self.backing.borrow()), Ghost(amount) => Tracked(checked) }
            record.debt()
        };
        proof_decl! { let ghost check = Some((checked.0@.0, checked.0@.1, before, vs@)); }
        if before == NO_DEBT as u64 {
            return {
                proof_decl! { let ghost receipt = DebtSettlement {
                    subject, checked: check, exchanged: None, birth_read: None, predecessor, decremented: None, returned: None,
                }; }
                proof_with! { |= Tracked((original, Ghost(receipt))) }
                ()
            };
        }
        proof_decl! {
            let tracked receipt = commit.tracked_unwrap();
            let tracked attempt = checked.1.tracked_unwrap();
            let tracked paid;
        }
        let debt = {
            proof_with! { Tracked(&mut *vs), Tracked(original), Tracked(self.backing.borrow()), Ghost(amount), Tracked(attempt),
            Tracked(self.debt_custody.borrow()), Tracked(receipt) => Tracked(paid) }
            record.take_debt()
        } as usize;
        proof_decl! {
            let ghost exchanged_view = vs@;
            let ghost exchange = Some((paid.0@.0, paid.0@.1, paid.1.value(), exchanged_view));
            let ghost mut born = None;
            let ghost mut decremented = None;
            let ghost mut returned = None;
        }
        if debt != NO_DEBT {
            proof_decl! { let ghost birth_read; }
            let birth = {
                proof_with! { Tracked(&mut *vs), Tracked(&paid.3), Tracked(self.backing.borrow()), Ghost(amount) => Ghost(birth_read) }
                record.birth()
            };
            proof_decl! {
                if paid.2.is_some() {
                    let tracked predecessor = paid.2.tracked_borrow();
                    let ghost key = predecessor.publication.value().binding.key;
                    let ghost cell = self.records@[debt as int];
                    assert(cell.key() == key);
                    assert(paid.2.is_some() == (debt != FIRST_EPOCH));
                    assert(receipt.value().amount == birth + 1);
                    receipt.value().project_install();
                    assert(predecessor.ordinary());
                    predecessor.forward_for(key, exchanged_view, vs@, receipt.value().amount);
                    self.project_record_at(debt);
                    assert(predecessor.acquired(cell.ref_count(), vs@, receipt.value().amount));
                }
            }
            proof_decl! { let ghost entered = vs@; let tracked released; }
            proof! { born = Some((birth_read.0, birth_read.1, birth, entered)); }
            proof_with! { Tracked(&mut *vs), Tracked(paid.2), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None) => Tracked(released) }
            self.release_record(debt, birth as u64 + 1);
            proof! {
                returned = released.0@.1;
                if released.0@.0.is_some() {
                    decremented = Some((entered, released.0@.0.unwrap()));
                }
            }
        }
        proof_decl! {
            let tracked updated = paid.3;
            let ghost receipt = DebtSettlement {
                subject, checked: check, exchanged: exchange, birth_read: born, predecessor, decremented, returned,
            };
        }
        proof_with! { |= Tracked((updated, Ghost(receipt))) }
        ()
    }

    #[verus_spec(pinned =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(initial): Tracked<&CohortSample>,
            Tracked(actor): Tracked<&SlotActor>,
            Tracked(raw): Tracked<RawActorRight>, Ghost(link_ns): Ghost<int>, Ghost(available): Ghost<u32>
            -> outcome: Tracked<CohortPin<'a>>
        requires
            head.uses(self, link_ns),
            self.encoding.valid(available, id), self.encoding.word(available, id) == expected,
            id != self.encoding.empty_id(),
            cohort.instance_id() == head.fast.tagged.history_id(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            actor.instance_id() == self.slot_actor_id(), actor.value().can_pin(),
            raw.instance_id() == self.slot_actor_id(), raw.key() == actor.key(), raw.value().is_none(),
            id != FIRST_EPOCH ==> {
                &&& self.record_at(id)
                &&& self.backing_namespace() != head.fast.tagged.namespace()
                &&& self.records@[id as int].ref_count().namespace() != head.fast.tagged.namespace()
                &&& initial.stored.instance_id() == head.fast.tagged.record_log_id()
                &&& initial.stored.value().word == expected && expected != UNINITIALIZED
                &&& initial.stored.value().identity.is_some()
                &&& initial.stored.value().publication.is_some()
                &&& initial.stored.value().publication.unwrap().binding.key == self.records@[id as int].key()
                &&& old(vs)@.contains(initial.stored.value().publication.unwrap().view)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            outcome@.raw.is_some() == (id != FIRST_EPOCH),
            outcome@.raw.is_some() ==> {
                let loaded = outcome@.raw.unwrap();
                &&& loaded.witnessed(self.records@[id as int].ref_count(), old(vs)@, loaded.terminal.returned)
                &&& final(vs)@.contains(loaded.terminal.returned)
                &&& loaded.units.is_some() ==> {
                    let units = loaded.units.unwrap();
                    &&& carries_raw(units.token.multiset(), Some(actor.key()))
                    &&& units.epoch_registered(self.free_epochs.start_id())
                }
            },
            outcome@.zero.is_some() == (outcome@.raw.is_some() && outcome@.raw.unwrap().units.is_none()),
            outcome@.zero.is_some() ==> {
                let evidence = outcome@.zero.unwrap();
                &&& evidence.conflicts(*initial, self.records@[id as int].ref_count(), head.fast.tagged.cohort_loc())
                &&& evidence.zero == outcome@.raw.unwrap().terminal
            },
            outcome@.pin.is_some() == (pinned && id != FIRST_EPOCH),
            outcome@.pin.is_some() ==> {
                let pin = outcome@.pin.unwrap();
                let units = pin.units.unwrap();
                let sample = outcome@.sample.unwrap();
                &&& Some(pin) == outcome@.raw && pin.units.is_some()
                &&& units.acquired(pin.count, final(vs)@, 1)
                &&& units.epoch_registered(self.free_epochs.start_id())
                &&& carries_raw(units.token.multiset(), Some(actor.key()))
                &&& sample.message.value().identity == Some((units.publication.instance_id(), units.birth))
                &&& sample.message.value().publication == Some(units.publication.value())
            },
            outcome@.sample.is_some() == (id == FIRST_EPOCH || outcome@.raw.unwrap().units.is_some()),
            outcome@.sample.is_some() == outcome@.sampled.is_some(),
            pinned == (outcome@.sample.is_some() && outcome@.sample.unwrap().message.value().word == expected),
            outcome@.sample.is_some() ==> {
                let sample = outcome@.sample.unwrap();
                let (entered, returned) = outcome@.sampled.unwrap();
                let word = sample.message.value().word;
                &&& entered == if outcome@.raw.is_some() { outcome@.raw.unwrap().terminal.returned } else { old(vs)@ }
                &&& final(vs)@.contains(returned)
                &&& sample.before.loc() == head.fast.tagged.cohort_loc()
                &&& sample.after.loc() == head.fast.tagged.cohort_loc()
                &&& sample.event.success_order == Ordering::Acquire
                &&& sample.event.failure_order.is_none() && sample.event.weak.is_none()
                &&& sample.before.hist().is_max_timestamp(sample.event.load_timestamp)
                &&& sample.after.hist().is_max_timestamp(sample.event.load_timestamp + 1)
                &&& update_success(sample.before, sample.after, entered, returned, word, word, Ordering::Acquire, sample.event)
                &&& sample.message.instance_id() == head.fast.tagged.record_log_id()
                &&& sample.message.key() == sample.event.load_timestamp
                &&& sample.message.value().view == sample.event.load_message_view
                &&& sample.message.value().decoded(cohort_encoding(self.capacity()), head.fast.tagged.record_registry())
                &&& sample.message.value().decoded_tip(cohort_encoding(self.capacity()), (self.link_directory(), self.capacity()))
                &&& sample.message.value().decoded_closure(cohort_encoding(self.capacity()), head.fast.tagged.inline_registration())
                &&& final(vs)@.contains(sample.message.value().view)
                &&& sample.message.value().publication.is_some() ==> {
                    let publication = sample.message.value().publication.unwrap();
                    &&& registered_publication(publication, self.free_records.keys())
                    &&& registered_epoch(publication, self.free_epochs.keys(), head.fast.tagged.inline_registration())
                    &&& EpochRegistration::described_by(publication)
                }
                &&& sample.message.value().describes_debt(head.fast.tagged.cohort_loc())
                &&& exact_debt(sample.debt, sample.message.value(), self.debt_id())
                &&& sample.debt.is_some() ==> debt_on_head(sample.debt.unwrap().value(),
                    cohort_encoding(self.capacity()), self.free_records.keys(), self.backing_id(),
                    self.free_epochs.keys(), head.fast.tagged.inline_registration())
            },
            outcome@.idle.is_some() == !outcome@.pin.is_some(),
            outcome@.idle.is_some() ==> {
                let right = outcome@.idle.unwrap();
                &&& right.instance_id() == self.slot_actor_id() && right.key() == actor.key() && right.value().is_none()
            },
            (id == FIRST_EPOCH || !outcome@.raw.unwrap().units.is_some()) ==> outcome@.idle == Some(raw),
            outcome@.released.is_some() == (id != FIRST_EPOCH && outcome@.raw.unwrap().units.is_some() && !pinned),
            outcome@.released.is_some() ==> {
                let released = outcome@.released.unwrap();
                let previous = outcome@.raw.unwrap().units.unwrap();
                &&& released.0.subject == ((previous.publication.instance_id(), previous.birth), previous.publication.value())
                &&& released.0.witnessed(self.records@[id as int].ref_count(), 1, outcome@.sampled.unwrap().1)
                &&& released.0.before >= 1 && final(vs)@.contains(released.0.view)
                &&& released.1.is_some() ==> {
                    let (bit, returned) = released.1.unwrap();
                    &&& returned.contains(released.0.view)
                    &&& self.free_records.released(id, bit, returned, final(vs)@)
                }
                &&& released.1.is_some() == (released.0.before == 1)
            },
        no_unwind
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof receipt borrows the physical record counter"
    )]
    pub(super) fn pin<'a>(&'a self, head: &LifoHead, expected: u64, id: usize) -> bool {
        if id == FIRST_EPOCH {
            proof_decl! { let tracked sample; let ghost entered = vs@; }
            let observed = {
                proof_with! { Tracked(vs), Tracked(cohort), Tracked(None), Tracked(None), Ghost((available, id)), Tracked(None) => Tracked(sample) }
                head.fast.tagged.current()
            };
            proof_decl! {
                let tracked outcome = CohortPin { pin: None, sample: Some(sample), sampled: Some((entered, vs@)), idle: Some(raw), raw: None, released: None, zero: None };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                observed == expected
            };
        }
        proof_decl! {
            self.project_record_at(id);
            let tracked source = RootPinSource {
                head: &head.fast.tagged, initial, backing: self.allocator_backing(), pair: (available, id),
            };
            let tracked acquired;
        }
        let acquired_pin = {
            proof_with! { Tracked(&mut *vs), Tracked(actor), Tracked(raw), Tracked(&source) => Tracked(acquired) }
            self.try_pin_record(id)
        };
        proof_decl! {
            let tracked (pin, idle, zero) = acquired;
            let ghost attempted = pin;
        }
        if !acquired_pin {
            return {
                proof_decl! {
                    let tracked outcome = CohortPin { pin: None, sample: None, sampled: None, idle, raw: Some(attempted), released: None, zero };
                }
                proof_with! { |= Tracked(outcome) }
                false
            };
        }
        proof_decl! {
            let tracked dependency = RootDependency::raw(pin.count, pin.units.tracked_borrow(), 1);
            let ghost tagged = &head.fast.tagged;
            let ghost bound = cohort_encoding(tagged.capacity());
            assert(tagged.capacity() == self.capacity());
            assert(bound == self.encoding);
            assert(bound.valid(available, id) && bound.record_id(id));
            assert(self.backing@.constant().1 == tagged.backing_id());
            assert(self.backing@.namespace() != tagged.namespace());
            assert(pin.count.namespace() != tagged.namespace() && pin.count.namespace() != self.backing@.namespace());
            assert(pin.count.backing_id() == tagged.backing_id());
            assert(tagged.registered_records().dom().contains(id as nat));
            assert(tagged.registered_records()[id as nat] == pin.count.key());
            assert(dependency.acquired(tagged.record_registry(), id, vs@));
            let tracked sample;
            let ghost entered = vs@;
        }
        let observed = {
            proof_with! {
                Tracked(&mut *vs), Tracked(cohort), Tracked(None), Tracked(Some((self.backing.borrow(), dependency))),
                Ghost((available, id)), Tracked(None) => Tracked(sample)
            }
            head.fast.tagged.current()
        };
        proof_decl! { let ghost sampled = Some((entered, vs@)); }
        if observed == expected {
            return {
                proof_decl! {
                    let tracked outcome = CohortPin { pin: Some(pin), sample: Some(sample), sampled, idle: None,
                        raw: Some(attempted), released: None, zero: None };
                }
                proof_with! { |= Tracked(outcome) }
                true
            };
        }
        proof_decl! {
            let tracked epochs = ready.borrow_epochs();
            let tracked records = ready.borrow_records();
            self.epoch_allocation_range(*ready);
            self.published_epoch_at(ready, pin.units.tracked_borrow());
            let tracked released;
        }
        proof_with! {
            Tracked(vs), Tracked(pin.units), Tracked(records), Tracked(epochs), Ghost(Some(actor.key())), Tracked(None) => Tracked(released)
        }
        self.release_record(id, 1);
        proof_decl! {
            let tracked outcome = CohortPin { pin: None, sample: Some(sample), sampled, idle: released.1,
                raw: Some(attempted), released: Some((released.0@.0.unwrap(), released.0@.1)), zero: None };
        }
        proof_with! { |= Tracked(outcome) }
        false
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<Option<ReferenceUnits>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>, Ghost(actor): Ghost<Option<nat>>,
            Tracked(unspent): Tracked<Option<EscrowRight>>
            -> outcome: Tracked<(Ghost<(Option<RecordDecrement>, Option<(IdRelease, ThreadView)>)>,
                Option<RawActorRight>, Option<bitmap_inventory::samples>, Ghost<Option<RawRetainer>>, Option<RejectedHandoff>, Ghost<Option<RejectedRetirement>>)>
        requires
            held.is_some() == (id != FIRST_EPOCH), actor.is_some() ==> held.is_some(),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
            unspent.is_some() ==> {
                &&& held.is_some() && actor.is_none()
                &&& {
                    let units = held.unwrap();
                    &&& unspent.unwrap().instance_id() == units.publication.instance_id() && unspent.unwrap().key() == units.birth
                    &&& units.publication.value().initial_references() == refs
                }
            },
            held.is_some() ==> {
                let units = held.unwrap();
                &&& self.record_at(id)
                &&& units.acquired(self.records@[id as int].ref_count(), old(vs)@, refs)
                &&& carries_raw(units.token.multiset(), actor)
                &&& self.epoch_at(units.publication.value().epoch.index(), units.publication.value().epoch)

            },
        ensures
            final(vs)@.contains(old(vs)@),
            outcome@.1.is_some() == actor.is_some(),
            outcome@.1.is_some() ==> {
                let permit = outcome@.1.unwrap();
                permit.instance_id() == self.slot_actor_id()
                    && permit.key() == actor.unwrap() && permit.value().is_none()
            },
            outcome@.0@.0.is_some() == held.is_some(),
            outcome@.2.is_some() == outcome@.0@.1.is_some(),
            outcome@.5@.is_some() == (outcome@.0@.0.is_some() && outcome@.0@.0.unwrap().retiring_actor().is_some()),
            outcome@.5@.is_some() ==> {
                let dec = outcome@.0@.0.unwrap();
                let attribution = outcome@.5@.unwrap();
                &&& dec.retiring_actor() == actor && actor.is_some() && outcome@.0@.1.is_some()
                &&& attribution.instance_id() == self.backing_id()
                &&& attribution.key() == dec.subject.0
                &&& attribution.value() == (outcome@.0@.1.unwrap().0.occupation, actor.unwrap())
            },
            outcome@.3@.is_some() == (unspent.is_some() && outcome@.0@.0.unwrap().before > refs),
            outcome@.4.is_some() == outcome@.3@.is_some(),
            outcome@.3@.is_some() ==> {
                let dec = outcome@.0@.0.unwrap();
                let retained = outcome@.3@.unwrap();
                &&& retained.witnessed(dec, (self.slot_actor_id(), self.capacity()), refs)
                &&& covers_handoff(outcome@.4.unwrap(), self.backing_id(), dec, retained)
            },
            if outcome@.0@.0.is_some() {
                let dec = outcome@.0@.0.unwrap();
                &&& dec.witnessed(self.records@[id as int].ref_count(), refs, old(vs)@)
                &&& {
                    let units = held.unwrap();
                    dec.subject == ((units.publication.instance_id(), units.birth), units.publication.value())
                }
                &&& outcome@.0@.1.is_some() == (dec.before == refs)
                &&& if outcome@.0@.1.is_some() {
                    let (returned, entered) = outcome@.0@.1.unwrap();
                    &&& entered.contains(dec.view)
                    &&& self.free_records.released_at_revision(id, returned, outcome@.2.unwrap(), entered, final(vs)@)
                    &&& returned.occupation == held.unwrap().publication.value().binding.occupation
                } else { final(vs)@ == dec.view }
            } else { outcome@.0@.1.is_none() && final(vs)@ == old(vs)@ },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches record release evidence to the unit return"
    )]
    pub(super) fn release_record(&self, id: usize, refs: u64) {
        if id == FIRST_EPOCH {
            return {
                proof_with! { |= Tracked((Ghost((None, None)), None, None, Ghost(None), None, Ghost(None))) }
                ()
            };
        }
        let record = &self.records[id];
        proof_decl! {
            self.project_record_at(id);
            let tracked have = held.tracked_unwrap();
            let tracked catalog = if actor.is_some() { Some(self.slot_actor_catalog()) } else { None };
            let ghost subject = ((have.publication.instance_id(), have.birth), have.publication.value());
            let tracked released;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(have), Tracked(self.backing.borrow()), Tracked(catalog), Ghost(actor), Tracked(unspent) => Tracked(released) }
            record.count().release(refs)
        };
        debug_assert!(before >= refs);
        proof_decl! {
            let ghost (prior, after, event) = released.1@;
            let ghost zero = if released.0.is_some() { Some(released.0.unwrap().0.receipt) } else { None };
            let ghost decrement = RecordDecrement { subject, zero, before, prior, after, event, view: vs@ };
        }
        if before == refs {
            proof_decl! { let tracked (zero, mut slot) = released.0.tracked_unwrap(); let ghost seen; }
            let epoch = {
                proof_with! { Tracked(&mut *vs), Tracked(EpochRead::Retired(&slot, &zero)), Ghost(refs) => Ghost(seen) }
                record.epoch()
            } as usize;
            proof_decl! {
                slot.forward_epoch(decrement.view, vs@);
                let tracked lifetime = slot.take_epoch(&zero, vs@);
                let tracked retired;
                let tracked returned;
            }
            proof_with! { Tracked(&mut *vs), Tracked(lifetime), Tracked(epochs) => Tracked(retired) }
            self.release_epoch(epoch);
            proof_decl! {
                let ghost entered = vs@;
                slot.fields().forward(decrement.view, entered);
                zero.forward(record.key().refs, decrement.view, entered);
            }
            proof_with! { Tracked(vs), Tracked(zero), Tracked(slot), Tracked(records), Tracked(retired), Tracked(self.backing.borrow()) => Tracked(returned) }
            record.return_slot(&self.free_records, id);
            proof_decl! {
                let tracked ready_right = if returned.3.is_some() { returned.3 } else { released.2 };
                let tracked result = (Ghost((Some(decrement), Some((returned.0@, entered)))), ready_right,
                    Some(returned.1), released.3, released.4, returned.2);
            }
            return {
                proof_with! { |= Tracked(result) }
                ()
            };
        }
        proof_decl! { let tracked result = (Ghost((Some(decrement), None)), released.2, None, released.3, released.4, Ghost(None)); }
        proof_with! { |= Tracked(result) }
        ()
    }
}
