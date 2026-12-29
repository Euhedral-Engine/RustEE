// verus: proven
//! Counted and inline epoch ownership for record storage.

use super::encoding::{Encoding, FIRST_EPOCH};
use super::epoch::Epoch;
use super::fast::FastHead;
use super::free_ids::FreeIds;
#[cfg(verus_keep_ghost)]
use super::free_ids::FreeWord;
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::link::initial_links;
use super::record::Record;
#[cfg(verus_keep_ghost)]
use super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::tagged::{cohort_encoding, tag};
#[cfg(verus_keep_ghost)]
use super::trusted::AvailabilityObservation;
#[cfg(verus_keep_ghost)]
use super::trusted::CohortRoots;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::EpochRegistration;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{BackingPred, MemberHandle, MemberId, MemberMode, RecordSupport};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{initial_directory, initial_order};
#[cfg(verus_keep_ghost)]
use super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::DebtCommitted;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{describes_links, matches_publication};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{RootBudget, has_predecessor};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{CohortAvailability, CohortReady, MarkObservation};
#[cfg(verus_keep_ghost)]
use super::trusted::{ActorPhase, SlotActor};
use super::trusted::{BackingInvariant, DebtInvariant, SlotActorCatalog};
#[cfg(verus_keep_ghost)]
use super::trusted::{LinkDirectory, LinkOwner, owns_write};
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
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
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
use super::trusted::id_model::IdLease;
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::{EpochRead, FieldState, FieldWrites, VacantRecord};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::ReferenceUnits;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{DebtDraft, RootPublication};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

mod construction;
mod retirement;
#[cfg(verus_keep_ghost)]
pub(super) use retirement::{DebtPaymentDone, DebtReleaseSeal, RootRetirement};
mod revalidation;
mod settlement;
#[cfg(verus_keep_ghost)]
pub(super) use settlement::DebtSettlementReceipt;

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
    #[allow(dead_code, reason = "optional per-slot attachment identity is proof-only")]
    pub(super) attachment: Ghost<Option<InstanceId>>,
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
        &&& self.fast.tagged.attachment() == lifo.attachment()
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
            self.fast.tagged.attachment() == lifo.attachment(),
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
            lifo.link_directory().dom() == Set::<nat>::range(0, lifo.links@.len()),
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

    pub(in crate::pool::banked_lifo) proof fn project_actor_ordinal(&self)
        ensures self.actor_ordinal() == self.fast.tagged.actor_registration().1,
    {}

    pub(in crate::pool) closed spec fn selector_identity(&self) -> (CellId, InstanceId) {
        (self.fast.tagged.loc(), self.fast.tagged.history_id())
    }

    pub(super) proof fn project_selector_identity(&self)
        ensures self.selector_identity() == (self.fast.tagged.loc(), self.fast.tagged.history_id()),
    {}

    pub(in crate::pool) closed spec fn cohort_location(&self) -> CellId {
        self.fast.tagged.cohort_loc()
    }

    pub(in crate::pool::banked_lifo) proof fn project_cohort_location(&self)
        ensures self.cohort_location() == self.fast.tagged.cohort_loc(),
    {}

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

    pub(in crate::pool) closed spec fn cohort_namespace(&self) -> int {
        self.fast.tagged.namespace()
    }

    pub(super) proof fn project_cohort_namespace(&self)
        ensures self.cohort_namespace() == self.fast.tagged.namespace(),
    {}

    pub(in crate::pool) closed spec fn inline_namespaces(&self) -> (int, int) {
        (self.initial_epoch.namespace(), self.initial_epoch.ref_count().namespace())
    }

    pub(super) proof fn project_inline_namespaces(&self)
        ensures self.inline_namespaces() == (self.initial_epoch.namespace(), self.initial_epoch.ref_count().namespace()),
    {}

    pub(in crate::pool) closed spec fn inline_visible(&self, view: ThreadView) -> bool {
        self.initial_epoch.initial_seen(view)
    }

    pub(super) proof fn carry_inline(&self, initial: ThreadView, view: ThreadView)
        requires self.inline_visible(initial), view.contains(initial),
        ensures self.initial_epoch.initial_seen(view),
    {
        self.initial_epoch.forward_initial(initial, view);
    }

    pub(in crate::pool) proof fn project_started_cohort_namespace(
        &self, lifo: &BankedLifo, view: ThreadView, owners: Map<nat, LinkOwner>,
        link_ns: int, head_ns: (int, int, int), epoch_ns: (int, int), full: bool,
    )
        requires self.started(lifo, view, owners, link_ns, head_ns, epoch_ns, full),
        ensures self.cohort_namespace() == head_ns.0, self.inline_namespaces() == epoch_ns, self.inline_visible(view),
    {}

    pub(in crate::pool) closed spec fn started(
        &self, lifo: &BankedLifo, view: ThreadView, owners: Map<nat, LinkOwner>,
        ns: int, head_ns: (int, int, int), epoch_ns: (int, int), full: bool,
    ) -> bool {
        &&& self.uses(lifo, ns)
        &&& self.fast.tagged.directory() == initial_directory(lifo.links@, owners.dom())
        &&& self.fast.namespaces() === seq![head_ns.0, head_ns.1, head_ns.2]
        &&& self.cohort_namespace() == head_ns.0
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
        &&& self.debt_custody@.constant().0 == self.free_records.start_id()
        &&& self.debt_custody@.constant().2 == self.backing_id()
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

    /// Lets an enrolled actor pin again. A departing member still counts its unit and is refused.
    pub(super) proof fn uncount_released(
        tracked &self, tracked actor: SlotActor, tracked member: &MemberHandle, tracked credit: OpenInvariantCredit,
    ) -> (tracked direct: SlotActor)
        requires
            self.backing_catalog() == self.slot_actor_id(),
            member.instance_id() == self.backing_id(), member.value().unit().is_none(),
            actor.instance_id() == self.slot_actor_id(), actor.value() == ActorPhase::for_member(member.key()),
        ensures
            direct.instance_id() == actor.instance_id() && direct.key() == actor.key(),
            direct.value() == ActorPhase::Direct(member.key()),
        opens_invariants any
    {
        let tracked backing = self.allocator_backing();
        let tracked direct;
        open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
            BackingPred::opened(backing.constant(), &registered);
            direct = BackingPred::uncount(&mut registered, actor, member);
        });
        direct
    }

    pub(super) proof fn allocator_debts(tracked &self) -> (tracked debts: &DebtInvariant)
        requires self.owns_debt_registry(),
        ensures debts.constant() == (self.free_records.start_id(), self.debt_id(), self.backing_id()),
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

    pub(in crate::pool) closed spec fn attachment(&self) -> Option<InstanceId> { self.attachment@ }

    pub(in crate::pool) open spec fn initial_loose_links(
        &self, owners: Map<nat, LinkOwner>, view: ThreadView, full: bool,
    ) -> bool {
        &&& forall|index: nat| #[trigger] owners.dom().contains(index) <==> !full && index < self.capacity()
        &&& forall|index: nat| #[trigger] owners.dom().contains(index)
            ==> owns_write(self.link_directory(), index, owners[index], view)
                && owners[index].payload.is_none()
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
        &&& self.free_records.namespace() != self.backing_namespace()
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
use super::trusted::startup::BankedReady;

#[verus_verify]
impl BankedLifo {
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
            proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(&mut None), Tracked(None) => Tracked(observed) }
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
            proof_with! { Tracked(&mut *vs), Tracked(&ready), Tracked(None), Tracked(None), Ghost(arbitrary()), Tracked(None), Tracked(&mut None), Tracked(None) => Tracked(evidence) }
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
            Tracked(epochs): Tracked<Option<&IdStart::ready>>
            -> retained: Tracked<(EpochLifetime, Option<ReferenceUnits>, MemberHandle, Option<&'a Epoch>)>
        requires
            member.instance_id() == self.backing_id(), self.epoch_at(id, member.key().epoch),
            member.key().member != MemberId::Drain,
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
            // The row keeps counting the record's unit until its release settles it.
            retained@.2.value() == {
                let charge = if id == FIRST_EPOCH { None } else { Some(retained@.0.pin().unwrap().charge_key()) };
                if record == FIRST_EPOCH { MemberMode::Direct(charge) } else { MemberMode::Departing(retained@.1.unwrap(), charge) }
            },
            id != FIRST_EPOCH ==> retained@.0.pin().unwrap().permit.is_none(),
            retained@.3.is_some() == (id != FIRST_EPOCH),
            retained@.3.is_some() ==> *retained@.3.unwrap() == self.epochs@[id as int],
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        clippy::needless_lifetimes,
        reason = "the proof attaches the retained pin and borrowed epoch to the unit return"
    )]
    pub(super) fn retain_epoch_from_record<'a>(&'a self, record: usize, id: usize) {
        if id == FIRST_EPOCH {
            proof_decl! {
                let tracked credit = create_open_invariant_credit();
                let tracked retained;
            }
            proof! {
                let tracked inline = inline.tracked_unwrap().clone_inline(vs@);
                let tracked backing = self.backing.borrow();
                if member.value().record().is_some() {
                    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        let tracked (unit, promoted) = BackingPred::move_to_direct(&mut registered, member, None);
                        retained = (inline, Some(unit), promoted, None);
                    });
                } else {
                    retained = (inline, None, member, None);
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
        proof_decl! { let tracked lifetime = (retained.0, Some(retained.2), retained.3, Some(epoch)); }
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
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(vs): Tracked<&mut ViewSeen>, Tracked(vacant): Tracked<VacantRecord>,
            Tracked(ready): Tracked<&IdStart::ready>, Tracked(bit): Tracked<IdLease>,
            Tracked(origin): Tracked<&RetainOrigin>, Tracked(epochs): Tracked<Option<&IdStart::ready>>
            -> published: Tracked<(RootBudget, Ghost<(FieldWrites, FieldState)>, RootPublication, DebtDraft, &'a ReferenceCount)>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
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
            published@.4 == self.records@[id as int].ref_count(),
            published@.2.instance_id() == published@.4.id(),
            published@.2.value().binding.key == self.records@[id as int].key(),
            published@.2.value().initial_references() == available as nat + 1,
            published@.2.value().binding.occupation == bit.occupation_id(),
            published@.2.value().binding.matches(&self.free_records, id),
            published@.2.value().view == final(vs)@,
            published@.3.instance_id() == published@.2.instance_id(),
            published@.3.key() == published@.2.key(),
            published@.3.value() == published@.2.value(), published@.3.paired(),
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
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof result borrows the published counter"
    )]
    pub(super) fn write_record<'a>(
        &'a self,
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
        proof_with! { Tracked(rise), Tracked(vs), Tracked(vacant), Tracked(ready), Tracked(bit), Ghost(&self.free_records), Ghost(id),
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
        proof_decl! {
            let tracked publication = (published.0, published.1, published.2, published.3, record.borrow_count());
        }
        proof_with! { |= Tracked(publication) }
        ()
    }
}
