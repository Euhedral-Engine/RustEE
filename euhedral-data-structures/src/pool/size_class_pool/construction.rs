// verus: proven
//! Construction of the shared storage and the empty class heads.

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::available_slots::AvailableSlots;
use super::drain_guard::SizeClassPoolAccess;
#[cfg(verus_keep_ghost)]
use super::proof::ValueVault;
use super::value_slots::ValueSlots;
use super::{
    BankedLifo, CachePadded, LifoHead, MAX_CLASS_ENTRIES, SizeClassPool, SizeClassPoolCapacityError,
};
#[cfg(verus_keep_ghost)]
use super::{CreditCall, CreditReceipt, CreditRequest};
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
use crate::pool::banked_lifo::StorageError;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::dispatch::slot_attachment;
use native::{HeadOwner, InitialHeadActors, Issuer, Ready, RosterInvariant, RosterStartup};
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;

mod native;

verus! {

#[allow(dead_code, reason = "constructor namespaces exist only in proofs")]
ghost struct StartupNamespaces {
    records: (int, int, int, int),
    epochs: (int, int, int),
    links: int,
    heads: (int, int, int),
    inline_epoch: (int, int),
    credit: int,
    bitmap: int,
    debt: int,
    actor_census: int,
    vault: int,
}

/// Namespace for the links shared by the class heads.
pub open spec fn class_link_namespace(base: int) -> int { base + 7 }

pub(super) open spec fn startup_bitmap_namespace(base: int) -> int { base + 14 }

pub(super) open spec fn startup_debt_namespace(base: int) -> int { base + 15 }

// The epoch inventory and the bank of direct charges use the two namespaces after the epoch bitmap.
pub(super) open spec fn startup_actor_census_namespace(base: int) -> int { base + 19 }

pub(super) open spec fn startup_vault_namespace(base: int) -> int { base + 20 }

spec fn startup_namespaces(base: int) -> StartupNamespaces {
    StartupNamespaces {
        records: (base, base + 1, base + 2, base + 3),
        epochs: (base + 4, base + 5, base + 16),
        links: class_link_namespace(base),
        heads: (base + 8, base + 9, base + 10),
        inline_epoch: (base + 11, base + 12),
        credit: base + 13,
        bitmap: startup_bitmap_namespace(base),
        debt: startup_debt_namespace(base),
        actor_census: startup_actor_census_namespace(base),
        vault: startup_vault_namespace(base),
    }
}

#[allow(dead_code, reason = "only proofs carry construction custody")]
pub tracked struct SizeClassPoolInitial {
    ghost initial_actors: Map<nat, InitialHeadActors>,
    ghost head_rosters: RosterStartup,
    tracked actor_census: RosterInvariant,
    ghost initial_owners: Map<nat, HeadOwner>,
    tracked banked: Ready,
    tracked issuer: Issuer,
    ghost head_views: Seq<ThreadView>,
    tracked access: Option<SizeClassPoolAccess>,
}

impl SizeClassPoolInitial {
    pub(in crate::pool) closed spec fn roster_start(self) -> RosterStartup { self.head_rosters }

    pub(in crate::pool) closed spec fn initial_actor_roster(self, index: nat) -> InitialHeadActors {
        self.initial_actors[index]
    }

    pub closed spec fn credit_calls(self) -> nat {
        self.issuer.value()
    }

    pub closed spec fn has_access(self) -> bool {
        self.access.is_some()
    }

    pub closed spec fn initial_access(self) -> SizeClassPoolAccess
        recommends self.has_access(),
    {
        self.access.unwrap()
    }

    pub closed spec fn same_pool_context(self, other: Self) -> bool {
        &&& self.banked == other.banked
        &&& self.issuer.instance_id() == other.issuer.instance_id()
        &&& self.actor_census == other.actor_census
        &&& self.head_rosters == other.head_rosters
        &&& self.head_views == other.head_views
        &&& self.initial_owners == other.initial_owners
        &&& self.initial_actors == other.initial_actors
    }

    pub proof fn same_pool_context_refl(self)
        ensures self.same_pool_context(self),
    {}

    pub proof fn same_pool_context_trans(a: Self, b: Self, c: Self)
        requires a.same_pool_context(b), b.same_pool_context(c),
        ensures a.same_pool_context(c),
    {}

    /// Takes the initial private access handle once, leaving the startup receipt ready for
    /// credit issuance and pool operations.
    pub proof fn take_access(tracked &mut self) -> (tracked access: SizeClassPoolAccess)
        requires old(self).has_access(),
        ensures
            access == old(self).initial_access(),
            !final(self).has_access(),
            final(self).credit_calls() == old(self).credit_calls(),
            final(self).same_pool_context(*old(self)),
    {
        self.access.tracked_take()
    }

    pub(super) closed spec fn banked(self) -> Ready {
        self.banked
    }

    pub(super) closed spec fn issuer(self) -> Issuer {
        self.issuer
    }

    pub(super) closed spec fn actor_census(self) -> RosterInvariant {
        self.actor_census
    }

    pub(super) closed spec fn head_view(self, class: nat) -> ThreadView {
        self.head_views[class as int]
    }

    pub(super) proof fn borrow_banked(tracked &self) -> (tracked ready: &Ready)
        ensures *ready == self.banked(),
    {
        &self.banked
    }

    pub(super) proof fn borrow_actor_census(tracked &self) -> (tracked roster: &RosterInvariant)
        ensures *roster == self.actor_census(),
    {
        &self.actor_census
    }

    pub(super) proof fn into_parts(tracked self) -> (tracked parts: (Ready, Issuer, RosterInvariant))
        ensures parts == (self.banked(), self.issuer(), self.actor_census()),
    {
        (self.banked, self.issuer, self.actor_census)
    }
}

#[allow(dead_code, reason = "only proofs track the head assembly")]
tracked struct HeadProgress {
    ghost initial_actors: Map<nat, InitialHeadActors>,
    tracked head_rosters: RosterStartup,
    tracked owners: Map<nat, HeadOwner>,
    ghost trace: Seq<(CachePadded<LifoHead>, ThreadView)>,
}

#[allow(dead_code, reason = "only proofs track the head assembly")]
struct HeadBuilder<'a> {
    lifo: &'a BankedLifo,
    progress: Tracked<HeadProgress>,
    view: Tracked<ViewSeen>,
    names: Ghost<StartupNamespaces>,
}

impl<'a> HeadBuilder<'a> {
    closed spec fn wf(&self) -> bool {
        let names = self.names@;
        &&& self.lifo.head_input(self.progress@.owners, self.view@@, names.links, false)
        &&& self.lifo.initial_loose_links(self.progress@.owners, self.view@@, false)
        &&& self.lifo.slot_actor_capacity() == self.lifo.capacity()
        &&& self.progress@.head_rosters.unbound()
        &&& self.progress@.head_rosters.catalog() == self.lifo.slot_actor_id()
        &&& self.progress@.head_rosters.access_state().valid()
        &&& self.progress@.head_rosters.access_state().private()
        &&& self.progress@.head_rosters.access_state().id() == self.lifo.slot_actor_id()
        &&& self.progress@.head_rosters.access_state().head_count() == self.lifo.slot_head_count()
        &&& forall|i: nat| i < self.lifo.slot_head_count() ==>
            #[trigger] self.progress@.head_rosters.access_state().count(i) == 0
        &&& self.progress@.trace.len() <= self.lifo.slot_head_count()
        &&& self.progress@.head_rosters.pending() == Set::<nat>::range(self.progress@.trace.len(), self.lifo.slot_head_count())
        &&& self.progress@.initial_actors.dom() == Set::<nat>::range(0, self.progress@.trace.len())
        &&& names.inline_epoch.0 != names.inline_epoch.1
        &&& self.lifo.backing_namespace() != names.inline_epoch.0
        &&& self.lifo.backing_namespace() != names.inline_epoch.1
        &&& forall|i: int| 0 <= i < self.progress@.trace.len() ==> {
            let entry = #[trigger] self.progress@.trace[i];
            &&& padded_inner(entry.0).links() == self.lifo.link_directory()
            &&& padded_inner(entry.0).uses(self.lifo, names.links)
            &&& padded_inner(entry.0).actor_ordinal() == i as nat
            &&& padded_inner(entry.0).started(self.lifo, entry.1, self.progress@.owners, names.links, names.heads, names.inline_epoch, false)
            &&& self.view@@.contains(entry.1)
            &&& self.progress@.initial_actors[i as nat].members().is_empty()
            &&& self.progress@.initial_actors[i as nat].bound(self.lifo.slot_actor_id(), i as nat,
                padded_inner(entry.0).selector_identity().1, 0)
        }
    }

    closed spec fn advanced(&self, before: Self) -> bool {
        &&& self.wf()
        &&& self.lifo == before.lifo
        &&& self.names == before.names
        &&& self.progress@.owners == before.progress@.owners
        &&& self.view@@.contains(before.view@@)
    }
    closed spec fn step_from(&self, before: Self, result: CachePadded<LifoHead>) -> bool {
        &&& self.advanced(before)
        &&& self.progress@.trace == before.progress@.trace.push((result, self.view@@))
    }

    closed spec fn records_steps<const N: usize>(
        heads: [CachePadded<LifoHead>; N], steps: Seq<Self>,
    ) -> bool {
        &&& steps.len() == N + 1
        &&& forall|i: int| 0 <= i < N ==>
            steps[i + 1].step_from(steps[i], #[trigger] heads@[i])
    }

    proof fn compose_steps<const N: usize>(
        heads: [CachePadded<LifoHead>; N], steps: Seq<Self>, count: nat,
    )
        requires
            Self::records_steps(heads, steps), count <= N,
            steps[0].wf(), steps[0].progress@.trace.len() == 0,
        ensures
            steps[count as int].advanced(steps[0]),
            steps[count as int].progress@.trace.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] heads@[i] == steps[count as int].progress@.trace[i].0,
        decreases count,
    {
        if count == 0 {
            ThreadView::contains_refl(steps[0].view@@);
        } else {
            let prev_count = (count - 1) as nat;
            Self::compose_steps(heads, steps, prev_count);
            let prior = steps[prev_count as int];
            let current = steps[count as int];
            assert(steps[prev_count as int + 1] == current);
            assert(current.step_from(prior, heads@[prev_count as int]));
            ThreadView::contains_trans(current.view@@, prior.view@@, steps[0].view@@);
            assert forall|i: int| 0 <= i < count implies
                #[trigger] heads@[i] == current.progress@.trace[i].0 by {
                if i != prev_count {
                    assert(heads@[i] == prior.progress@.trace[i].0);
                }
            }
        }
    }

}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// The request passes the checks before banked storage construction.
    pub closed spec fn requests_storage(max_entries: usize) -> bool {
        &&& 0 < max_entries <= Self::supported_entries()
        &&& max_entries as nat * size_of::<PAtomicWeakU64>() as nat <= isize::MAX
        &&& AvailableSlots::layout_fits(max_entries as u32)
    }

    /// This class was built empty against the shared link directory.
    pub closed spec fn class_starts_empty(&self, index: nat, base: int, view: ThreadView, startup: SizeClassPoolInitial) -> bool {
        let names = startup_namespaces(base);
        let head = self.head_at(index);
        &&& index < CLASSES
        &&& head.links() == self.lifo.link_directory()
        &&& head.actor_ordinal() == index
        &&& head.started(&self.lifo, startup.head_views[index as int], startup.initial_owners,
            names.links, names.heads, names.inline_epoch, false)
        &&& view.contains(startup.head_views[index as int])
        &&& startup.initial_actors[index].bound(self.lifo.slot_actor_id(), index, head.selector_identity().1, 0)
        &&& startup.initial_actors[index].members().is_empty()
    }

    /// Identity of the physical head for this class.
    pub closed spec fn class_head_identity(&self, class: nat) -> (CellId, InstanceId)
        recommends class < CLASSES,
    {
        self.head_at(class).selector_identity()
    }

    /// This class is bound to the pool's shared banked storage and link namespace.
    pub closed spec fn class_head_ready(&self, class: nat, base: int) -> bool {
        &&& class < CLASSES
        &&& self.head_at(class).actor_ordinal() == class
        &&& self.head_at(class).uses(&self.lifo, class_link_namespace(base))
    }

    /// A started pool's class heads walk the links its slots own, on one actor census.
    pub(super) proof fn started_class_walk(
        &self, max_entries: usize, base: int, view: ThreadView, startup: SizeClassPoolInitial, class: nat,
    )
        requires self.started(max_entries, base, view, startup), class < CLASSES,
        ensures
            self.walks_class(class, base),
            self.slots.slot_actor_id() == self.lifo.slot_actor_id(),
    {
        assert(self.class_starts_empty(class, base, view, startup));
        assert(self.class_head_ready(class, base));
    }

    /// This class's head can use the pool's record inventory.
    pub closed spec fn class_record_operations_ready(&self, class: nat, startup: SizeClassPoolInitial) -> bool {
        &&& class < CLASSES
        &&& self.head_at(class).record_operations_ready(&self.lifo, startup.banked)
        &&& self.head_at(class).census_ready(&self.lifo, startup.actor_census)
    }

    pub proof fn started_class_record_operations(
        &self, max_entries: usize, base: int, view: ThreadView, startup: SizeClassPoolInitial, class: nat,
    )
        requires self.started(max_entries, base, view, startup), class < CLASSES,
        ensures self.class_record_operations_ready(class, startup),
    {}

    pub closed spec fn heads_ready(&self, base: int) -> bool {
        forall|class: nat| class < CLASSES ==> #[trigger] self.class_head_ready(class, base)
    }

    pub proof fn project_class_head(&self, class: nat, base: int)
        requires self.heads_ready(base), class < CLASSES,
        ensures self.class_head_ready(class, base),
    {}

    pub(super) proof fn use_class_head(&self, class: nat, base: int, head: &LifoHead)
        requires self.class_head_ready(class, base), *head == self.head_at(class),
        ensures
            head.uses(&self.lifo, class_link_namespace(base)),
            head.selector_identity() == self.class_head_identity(class),
    {}

    /// Identity of the bounded actors shared with the class heads and slot bitmap.
    pub closed spec fn slot_actor_id(&self) -> vstd::tokens::InstanceId {
        self.lifo.slot_actor_id()
    }

    /// Identity of the credit count shared by all classes.
    pub closed spec fn credit_id(&self) -> InstanceId {
        self.slots.identity()
    }

    pub(super) proof fn project_credit_id(&self)
        ensures self.credit_id() == self.slots.identity(),
    {}

    /// The startup receipt can issue call rights for this pool.
    pub closed spec fn can_issue_credit(&self, base: int, startup: SizeClassPoolInitial) -> bool {
        &&& startup.issuer.instance_id() == self.credit_id()
        &&& self.slots.well_formed(startup_bitmap_namespace(base))
        &&& self.lifo.storage_ready(startup.banked)
    }

    pub(super) proof fn credit_issuer<'a>(
        tracked &self, base: int, tracked startup: &'a SizeClassPoolInitial,
    ) -> (tracked issuer: &'a Issuer)
        requires self.can_issue_credit(base, *startup),
        ensures issuer.instance_id() == self.credit_id(), issuer.value() == startup.credit_calls(),
    {
        &startup.issuer
    }

    /// Issues a distinct affine right before an operation is dispatched.
    pub proof fn issue_credit(
        tracked &self, base: int, tracked startup: &mut SizeClassPoolInitial, request: CreditRequest,
    ) -> (tracked call: CreditCall)
        requires self.can_issue_credit(base, *old(startup)),
        ensures
            self.can_issue_credit(base, *final(startup)),
            final(startup).credit_calls() == old(startup).credit_calls() + 1,
            final(startup).has_access() == old(startup).has_access(),
            old(startup).has_access() ==> final(startup).initial_access() == old(startup).initial_access(),
            final(startup).same_pool_context(*old(startup)),
            call.instance_id() == self.credit_id(),
            call.key() == old(startup).credit_calls(),
            call.value() == request,
    {
        self.slots.issue(&mut startup.issuer, request, startup_bitmap_namespace(base))
    }

    /// Current credit traffic since construction. The four values are
    /// the initial timestamp, subsequent credit updates, grant or refusal
    /// decisions, and changing bitmap edits. A release cannot fund a
    /// second edit without a fresh grant. The event anchors the sample.
    pub proof fn admission_counts(
        tracked &self, base: int, tracked startup: &SizeClassPoolInitial, tracked event: &CreditReceipt,
    ) -> (counts: (nat, nat, nat, nat))
        requires
            self.can_issue_credit(base, *startup),
            event.instance_id() == self.credit_id(), event.element().2.returned_slot.is_none(),
        ensures ({
            let (first, credits, admissions, edits) = counts;
            &&& first < event.element().1 <= first + credits
            &&& 1 <= admissions <= startup.credit_calls()
            &&& credits <= startup.credit_calls()
            &&& credits <= 2 * admissions
            &&& edits <= 2 * admissions
        }),
    {
        self.slots.admission_counts(startup_bitmap_namespace(base), &startup.issuer, event)
    }

    /// A full refusal requires strictly more issued credit calls than pool capacity.
    pub proof fn refusal_bound(
        tracked &self, base: int, tracked startup: &SizeClassPoolInitial, tracked event: &CreditReceipt,
    )
        requires
            self.can_issue_credit(base, *startup),
            event.instance_id() == self.credit_id(),
            event.element().2.full(),
        ensures self.slots() < startup.credit_calls(),
    {
        self.slots.refusal_bound(startup_bitmap_namespace(base), &startup.issuer, event);
    }

    /// A full refusal alongside one unspent credit call requires strictly more than `slots() + 1` issued calls.
    pub proof fn unspent_refusal_bound(
        tracked &self,
        base: int,
        tracked startup: &SizeClassPoolInitial,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            self.can_issue_credit(base, *startup),
            event.instance_id() == self.credit_id(),
            unspent.instance_id() == self.credit_id(),
            event.element().2.full(),
        ensures self.slots() + 1 < startup.credit_calls(),
    {
        self.slots.unspent_refusal_bound(startup_bitmap_namespace(base), &startup.issuer, event, unspent);
    }

    /// Any return completed strictly before a later credit event is recorded in that event's completed returns.
    pub proof fn return_recorded(
        tracked &self,
        base: int,
        tracked startup: &SizeClassPoolInitial,
        tracked returned: &CreditReceipt,
        tracked event: &CreditReceipt,
    )
        requires
            self.can_issue_credit(base, *startup),
            returned.instance_id() == self.credit_id(),
            event.instance_id() == self.credit_id(),
            returned.element().2.returned_slot.is_some(),
            returned.element().1 < event.element().1,
        ensures
            event.element().2.completed_returns.contains(returned.element().1),
    {
        self.slots.return_recorded(startup_bitmap_namespace(base), returned, event);
        if event.element().2.returned_slot.is_none() {
            super::available_slots::traffic::nested(*returned, *event);
        }
    }

    /// Two credit events with distinct call identifiers occur at distinct timestamps.
    pub proof fn distinct_return_timestamps(
        tracked &self,
        base: int,
        tracked startup: &SizeClassPoolInitial,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
    )
        requires
            self.can_issue_credit(base, *startup),
            first.instance_id() == self.credit_id(),
            second.instance_id() == self.credit_id(),
            first.element().0 != second.element().0,
        ensures
            first.element().1 != second.element().1,
    {
        self.slots.distinct_return_timestamps(startup_bitmap_namespace(base), first, second);
    }

    /// A full refusal after `stamps` completed returns requires strictly more than
    /// `slots() + 2 * stamps.len()` issued credit calls.
    pub proof fn recycled_refusal_bound(
        tracked &self,
        base: int,
        tracked startup: &SizeClassPoolInitial,
        tracked event: &CreditReceipt,
        stamps: Set<nat>,
    )
        requires
            self.can_issue_credit(base, *startup),
            event.instance_id() == self.credit_id(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.slots() + 2 * event.element().2.completed_returns.len() < startup.credit_calls(),
            self.slots() + 2 * stamps.len() < startup.credit_calls(),
    {
        self.slots.recycled_refusal_bound(startup_bitmap_namespace(base), &startup.issuer, event, stamps);
    }

    /// A full refusal after `stamps` completed returns alongside one unspent credit call requires
    /// strictly more than `slots() + 2 * stamps.len() + 1` issued credit calls.
    pub proof fn unspent_recycled_refusal_bound(
        tracked &self,
        base: int,
        tracked startup: &SizeClassPoolInitial,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
        stamps: Set<nat>,
    )
        requires
            self.can_issue_credit(base, *startup),
            event.instance_id() == self.credit_id(),
            unspent.instance_id() == self.credit_id(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.slots() + 2 * event.element().2.completed_returns.len() + 1 < startup.credit_calls(),
            self.slots() + 2 * stamps.len() + 1 < startup.credit_calls(),
    {
        self.slots.unspent_recycled_refusal_bound(
            startup_bitmap_namespace(base), &startup.issuer, event, unspent, stamps,
        );
    }

    /// The pool and startup receipt are ready for class operations at `view`.
    /// Preserved across `take_access`, `issue_credit`, `issue_return_rights`, and view advances.
    pub closed spec fn ready(&self, max_entries: usize, base: int, view: ThreadView,
        startup: SizeClassPoolInitial) -> bool {
        let names = startup_namespaces(base);
        &&& self.slots() == max_entries
        &&& self.heads_ready(base)
        &&& self.lifo.capacity() == max_entries
        &&& self.lifo.attachment() == Some(self.vault@.attachment_id())
        &&& self.vault@.matches_slots(&self.slots)
        &&& self.vault@.classes() == CLASSES as nat
        &&& self.vault@.namespace() == names.vault
        &&& BankedLifo::storage_fits(max_entries as u32)
        &&& self.lifo.storage_ready(startup.banked)
        &&& self.lifo.owns_debt_registry()
        &&& self.lifo.debt_namespace() == names.debt
        &&& self.slots.link_directory() == self.lifo.link_directory()
        &&& self.lifo.slot_actor_capacity() == max_entries
        &&& self.slots.slot_actor_id() == self.slot_actor_id()
        &&& !self.lifo.has_initial_slot_actors(startup.banked)
        &&& self.slots.well_formed(names.bitmap)
        &&& self.slots.credit_ns() == names.credit
        &&& self.can_issue_credit(base, startup)
        &&& startup.head_views.len() == CLASSES
        &&& startup.initial_actors.dom() == Set::<nat>::range(0, CLASSES as nat)
        &&& startup.head_rosters.unbound() && startup.head_rosters.pending().is_empty()
        &&& startup.actor_census.constant() == (self.slot_actor_id(), max_entries as u32)
        &&& startup.actor_census.namespace() == names.actor_census
        &&& startup.head_rosters.catalog() == self.lifo.slot_actor_id()
        &&& forall|i: nat| i < CLASSES ==> #[trigger] self.class_starts_empty(i, base, view, startup)
        &&& forall|i: nat| i < CLASSES ==> #[trigger] self.class_record_operations_ready(i, startup)
    }

    /// Carries pool readiness forward to any thread view that contains `created`.
    pub proof fn carry_ready(
        &self, max_entries: usize, base: int, created: ThreadView, acquired: ThreadView,
        startup: SizeClassPoolInitial,
    )
        requires self.ready(max_entries, base, created, startup), acquired.contains(created),
        ensures self.ready(max_entries, base, acquired, startup),
    {
        assert forall|i: nat| i < CLASSES implies #[trigger] self.class_starts_empty(i, base, acquired, startup) by {
            assert(self.class_starts_empty(i, base, created, startup));
            ThreadView::contains_trans(acquired, created, startup.head_views[i as int]);
        };
    }

    /// Taking access or issuing credits preserves pool readiness.
    pub proof fn ready_after_update(
        &self, max_entries: usize, base: int, view: ThreadView,
        before: SizeClassPoolInitial, after: SizeClassPoolInitial,
    )
        requires
            self.ready(max_entries, base, view, before),
            self.can_issue_credit(base, after),
            after.same_pool_context(before),
        ensures self.ready(max_entries, base, view, after),
    {
        assert forall|i: nat| i < CLASSES implies #[trigger] self.class_starts_empty(i, base, view, after) by {
            assert(self.class_starts_empty(i, base, view, before));
        };
        assert forall|i: nat| i < CLASSES implies #[trigger] self.class_record_operations_ready(i, after) by {
            assert(self.class_record_operations_ready(i, before));
        };
    }

    /// Taking the initial private access handle or issuing credits preserves `can_issue_credit` and `ready`.
    pub proof fn ready_after_take_access(
        &self, max_entries: usize, base: int, view: ThreadView,
        before: SizeClassPoolInitial, after: SizeClassPoolInitial,
    )
        requires
            self.ready(max_entries, base, view, before),
            after.same_pool_context(before),
        ensures
            self.can_issue_credit(base, after),
            self.ready(max_entries, base, view, after),
    {
        self.ready_after_update(max_entries, base, view, before, after);
    }

    pub closed spec fn started(&self, max_entries: usize, base: int, view: ThreadView,
        startup: SizeClassPoolInitial) -> bool {
        &&& self.ready(max_entries, base, view, startup)
        &&& startup.credit_calls() == 0
        &&& startup.has_access()
        &&& startup.initial_access().starts(self.vault_id(), self.slot_actor_id(), max_entries as nat, CLASSES as nat)
    }

    pub closed spec fn has_default_startup(&self) -> bool {
        &&& self.slots() == Self::DEFAULT_MAX_ENTRIES
        &&& self.default_startup@.is_some()
        &&& {
            let start = self.default_startup@.unwrap();
            self.started(Self::DEFAULT_MAX_ENTRIES, 0, start.0@, start.1)
        }
    }

    pub proof fn take_default_startup(tracked &mut self) -> (tracked start: (ViewSeen, SizeClassPoolInitial))
        requires old(self).has_default_startup(),
        ensures
            !final(self).has_default_startup(),
            final(self).started(Self::DEFAULT_MAX_ENTRIES, 0, start.0@, start.1),
            final(self).slots() == Self::DEFAULT_MAX_ENTRIES,
    {
        let ghost before = *self;
        let tracked start = self.default_startup.borrow_mut().tracked_take();
        self.preserve_default_startup(before, start.0@, start.1);
        start
    }

    pub(super) proof fn preserve_default_startup(
        &self, prior: Self, view: ThreadView, startup: SizeClassPoolInitial,
    )
        requires
            prior.started(Self::DEFAULT_MAX_ENTRIES, 0, view, startup),
            self.heads == prior.heads, self.lifo == prior.lifo,
            self.slots == prior.slots, self.vault == prior.vault,
        ensures
            self.started(Self::DEFAULT_MAX_ENTRIES, 0, view, startup),
            self.slots() == Self::DEFAULT_MAX_ENTRIES,
            self.default_startup@.is_some() && self.default_startup@.unwrap().0@ == view
                && self.default_startup@.unwrap().1 == startup ==> self.has_default_startup(),
    {
        assert forall|i: nat| i < CLASSES implies #[trigger] self.class_head_ready(i, 0) by {
            assert(prior.class_head_ready(i, 0));
        };
        assert forall|i: nat| i < CLASSES implies #[trigger] self.class_starts_empty(i, 0, view, startup) by {
            assert(prior.class_starts_empty(i, 0, view, startup));
        };
        assert forall|i: nat| i < CLASSES implies #[trigger] self.class_record_operations_ready(i, startup) by {
            assert(prior.class_record_operations_ready(i, startup));
        };
    }

    /// Projects readiness and initial access facts from `started`.
    pub proof fn project_started(
        &self, max_entries: usize, base: int, view: ThreadView, startup: SizeClassPoolInitial,
    )
        requires self.started(max_entries, base, view, startup),
        ensures
            self.ready(max_entries, base, view, startup),
            startup.credit_calls() == 0,
            startup.has_access(),
            startup.initial_access().starts(self.vault_id(), self.slot_actor_id(), max_entries as nat, CLASSES as nat),
    {}

    pub(super) proof fn project_ready_base(
        &self, max_entries: usize, base: int, view: ThreadView, startup: SizeClassPoolInitial,
    )
        requires self.ready(max_entries, base, view, startup),
        ensures
            self.slots() == max_entries,
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.slots.identity() == self.credit_id(),
            self.can_issue_credit(base, startup),
            self.slots.value_locations().len() == self.slots(),
            self.lifo.capacity() == max_entries,
            self.lifo.slot_actor_id() == self.slot_actor_id(),
            self.slots.slot_actor_id() == self.slot_actor_id(),
            self.slots.link_directory() == self.lifo.link_directory(),
            self.lifo.attachment() == Some(self.vault@.attachment_id()),
            self.vault@.matches_slots(&self.slots),
            self.vault@.classes() == CLASSES as nat,
            self.vault@.namespace() == startup_vault_namespace(base),
            self.lifo.storage_ready(startup.banked()),
    {
        self.slots.project_value_locations_len(startup_bitmap_namespace(base));
    }

    pub(super) proof fn project_ready_class(
        &self, max_entries: usize, base: int, view: ThreadView, startup: SizeClassPoolInitial, class: nat,
    )
        requires self.ready(max_entries, base, view, startup), class < CLASSES,
        ensures
            self.slots() == max_entries,
            self.walks_class(class, base),
            self.class_head_ready(class, base),
            self.class_record_operations_ready(class, startup),
            self.lifo.capacity() == max_entries,
            self.lifo.slot_actor_id() == self.slot_actor_id(),
            self.lifo.attachment() == Some(self.vault@.attachment_id()),
            self.vault@.matches_slots(&self.slots),
            self.vault@.classes() == CLASSES as nat,
            self.vault@.namespace() == startup_vault_namespace(base),
            self.lifo.storage_ready(startup.banked()),
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.slots.identity() == self.credit_id(),
            self.slots.value_locations().len() == self.slots(),
            self.slots.link_directory() == self.lifo.link_directory(),
            self.slots.slot_actor_id() == self.slot_actor_id(),
            self.head_at(class).uses(&self.lifo, class_link_namespace(base)),
            self.head_at(class).actor_ordinal() == class,
            self.head_at(class).cohort_namespace() == base + 8,
            self.vault@.history_id() == self.vault_id(),
            self.head_at(class).record_operations_ready(&self.lifo, startup.banked()),
            self.head_at(class).census_ready(&self.lifo, startup.actor_census()),
            self.head_at(class).inline_visible(startup.head_view(class)),
            view.contains(startup.head_view(class)),
    {
        self.project_ready_base(max_entries, base, view, startup);
        assert(self.class_starts_empty(class, base, view, startup));
        assert(self.class_head_ready(class, base));
        assert(self.class_record_operations_ready(class, startup));
        let names = startup_namespaces(base);
        self.head_at(class).project_started_cohort_namespace(
            &self.lifo, startup.head_views[class as int], startup.initial_owners,
            names.links, names.heads, names.inline_epoch, false,
        );
    }

    pub(super) proof fn startup_custody(&self, max_entries: usize, base: int, view: ThreadView,
        startup: SizeClassPoolInitial)
        requires self.started(max_entries, base, view, startup),
        ensures
            self.lifo.storage_ready(startup.banked()),
            self.lifo.owns_debt_registry(),
            self.lifo.debt_namespace() == startup_debt_namespace(base),
            self.slots.link_directory() == self.lifo.link_directory(),
            self.lifo.slot_actor_capacity() == max_entries,
            self.slots.slot_actor_id() == self.slot_actor_id(),
            !self.lifo.has_initial_slot_actors(startup.banked()),
            self.slots.well_formed(startup_bitmap_namespace(base)),
            startup.issuer().instance_id() == self.slots.identity(),
            startup.issuer().value() == 0,
            startup.actor_census().constant() == (self.slot_actor_id(), max_entries as u32),
            startup.actor_census().namespace() == startup_actor_census_namespace(base),
    {
    }

    pub(in crate::pool) proof fn project_class_actor_startup(
        &self, max_entries: usize, base: int, view: ThreadView, startup: SizeClassPoolInitial, index: nat,
    )
        requires self.started(max_entries, base, view, startup), index < CLASSES,
        ensures
            startup.roster_start().unbound() && startup.roster_start().pending().is_empty(),
            startup.roster_start().catalog() == self.slot_actor_id(),
            startup.initial_actor_roster(index).members().is_empty(),
            startup.initial_actor_roster(index).bound(self.slot_actor_id(), index, self.class_head_identity(index).1, 0),
    {
        assert(self.class_starts_empty(index, base, view, startup));
    }

    pub proof fn started_class(&self, max_entries: usize, base: int, view: ThreadView,
        startup: SizeClassPoolInitial, index: nat)
        requires self.started(max_entries, base, view, startup), index < CLASSES,
        ensures self.class_starts_empty(index, base, view, startup),
    {
    }
}

} // verus!

#[verus_verify]
impl HeadBuilder<'_> {
    #[verus_spec(result =>
        requires old(self).wf(), old(self).progress@.trace.len() < old(self).lifo.slot_head_count(),
        ensures final(self).step_from(*old(self), result),
    )]
    #[inline(always)]
    fn step(&mut self) -> CachePadded<LifoHead> {
        proof_decl! {
            let ghost saved = *self;
            let ghost names = self.names@;
            let ghost ordinal = saved.progress@.trace.len();
            let tracked mut owners = Map::tracked_empty();
            let tracked mut view = ViewSeen::new();
            tracked_swap(&mut self.progress.borrow_mut().owners, &mut owners);
            tracked_swap(self.view.borrow_mut(), &mut view);
            let tracked built;
        }
        let head = {
            proof_with! { Ghost(names.links), Ghost(names.heads), Ghost(names.inline_epoch),
            Tracked(owners), Tracked(view), Ghost(ordinal), Tracked(&mut self.progress.borrow_mut().head_rosters),
            Tracked(None) => Tracked(built) }
            self.lifo.head(false)
        };
        let padded = CachePadded::new(head);
        proof! {
            let trace = saved.progress@.trace.push((padded, built.1@));
            assert forall|i: int| 0 <= i < trace.len() implies {
                let entry = #[trigger] trace[i];
                &&& padded_inner(entry.0).links() == self.lifo.link_directory()
                &&& padded_inner(entry.0).uses(self.lifo, names.links)
                &&& padded_inner(entry.0).actor_ordinal() == i as nat
                &&& padded_inner(entry.0).started(self.lifo, entry.1, built.0,
                    names.links, names.heads, names.inline_epoch, false)
                &&& built.1@.contains(entry.1)
            } by {
                if i == saved.progress@.trace.len() {
                    ThreadView::contains_refl(built.1@);
                } else {
                    assert(trace[i] == saved.progress@.trace[i]);
                    ThreadView::contains_trans(built.1@, saved.view@@, trace[i].1);
                }
            }
            self.progress.borrow_mut().initial_actors = self.progress@.initial_actors.insert(ordinal, built.2@);
            self.progress.borrow_mut().owners = built.0;
            self.progress.borrow_mut().trace = trace;
            *self.view.borrow_mut() = built.1;
            let count = self.lifo.slot_head_count();
            range_set_properties(ordinal, count);
            range_set_properties(ordinal + 1, count);
            range_set_properties(0nat, ordinal);
            range_set_properties(0nat, ordinal + 1);
            assert(self.progress@.head_rosters.pending() =~= Set::<nat>::range(ordinal + 1, count));
            assert(self.progress@.initial_actors.dom() =~= Set::<nat>::range(0, ordinal + 1));
            assert forall|i: int| 0 <= i < trace.len() implies
                self.progress@.initial_actors[i as nat].bound(self.lifo.slot_actor_id(), i as nat,
                    padded_inner(#[trigger] trace[i].0).selector_identity().1, 0) by {
                if i == ordinal {
                    assert(self.progress@.initial_actors[i as nat] == built.2@);
                } else {
                    assert(trace[i] == saved.progress@.trace[i]);
                    assert(self.progress@.initial_actors[i as nat] == saved.progress@.initial_actors[i as nat]);
                }
            }
            assert forall|i: nat| i < count implies
                #[trigger] self.progress@.head_rosters.access_state().count(i) == 0 by {
                if i != ordinal {
                    assert(saved.progress@.head_rosters.access_state().count(i) == 0);
                }
            };
            assert(self.wf());
        }
        padded
    }
}

#[verus_verify]
impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Creates an empty pool capped at the requested total number of stored values.
    ///
    /// Allocates storage for all entries at construction. Returns the requested limit on failure.
    #[verus_spec(result =>
        with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
            -> construction: Tracked<(ViewSeen, Option<SizeClassPoolInitial>, Ghost<bool>)>
        ensures
            construction@.0@.contains(initial@),
            construction@.1.is_some() == result.is_ok(),
            construction@.2@ == Self::requests_storage(max_entries),
            (max_entries == 0 || max_entries > Self::supported_entries()) ==> result.is_err() && !construction@.2@,
            result.is_err() ==> result.unwrap_err().requested == max_entries,
            result.is_ok() ==> {
                let pool = result.unwrap();
                let startup = construction@.1.unwrap();
                &&& pool.slots() == max_entries
                &&& pool.heads_ready(base)
                &&& pool.can_issue_credit(base, startup)
                &&& startup.credit_calls() == 0
                &&& pool.started(max_entries, base, construction@.0@, startup)
            },
    )]
    pub fn with_max_entries(max_entries: usize) -> Result<Self, SizeClassPoolCapacityError> {
        let error = SizeClassPoolCapacityError {
            requested: max_entries,
        };
        if max_entries == 0 || max_entries > MAX_CLASS_ENTRIES {
            proof! { ThreadView::contains_refl(initial@); }
            return {
                proof_with! { |= Tracked((initial, None, Ghost(false))) }
                Err(error)
            };
        }
        proof_decl! { let tracked construction; }
        let allocated = {
            proof_with! { Ghost(base), Tracked(initial) => Tracked(construction) }
            Self::allocate(max_entries)
        };
        if allocated.is_err() {
            return {
                proof_with! { |= Tracked(construction) }
                Err(error)
            };
        }
        proof_with! { |= Tracked(construction) }
        Ok(allocated.unwrap())
    }

    #[verus_spec(result =>
        with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
            -> construction: Tracked<(ViewSeen, Option<SizeClassPoolInitial>, Ghost<bool>)>
        requires 0 < max_entries <= Self::supported_entries(),
        ensures
            construction@.0@.contains(initial@),
            construction@.1.is_some() == result.is_ok(),
            construction@.2@ == Self::requests_storage(max_entries),
            result.is_ok() ==> {
                let pool = result.unwrap();
                let startup = construction@.1.unwrap();
                &&& pool.slots() == max_entries
                &&& pool.heads_ready(base)
                &&& pool.can_issue_credit(base, startup)
                &&& startup.credit_calls() == 0
                &&& pool.started(max_entries, base, construction@.0@, startup)
            },
    )]
    fn allocate(max_entries: usize) -> Result<Self, StorageError> {
        if !BankedLifo::array_fits::<PAtomicWeakU64>(max_entries)
            || AvailableSlots::check_layout(max_entries as u32).is_err()
        {
            proof! { ThreadView::contains_refl(initial@); }
            return {
                proof_with! { |= Tracked((initial, None, Ghost(false))) }
                Err(StorageError)
            };
        }
        let capacity = max_entries as u32;
        proof_decl! {
            let ghost names = startup_namespaces(base);
            let ghost initial_view = initial@;
            let tracked (Tracked(att_inst), Tracked(att_attached), Tracked(_att_tickets)) =
                slot_attachment::Instance::initialize();
            let tracked built;
        }
        let lifo = {
            proof_with! { Ghost(names.records), Ghost(names.epochs), Ghost(names.links), Ghost(names.debt), Ghost(CLASSES as nat),
            Ghost(Some(att_inst.id())), Tracked(initial) => Tracked(built) }
            BankedLifo::new(capacity, false)
        };
        if lifo.is_err() {
            return {
                proof_decl! { let tracked failure = (built.0, None::<SizeClassPoolInitial>, Ghost(true)); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let lifo = lifo.unwrap();
        proof_decl! {
            let tracked (owners, mut ready) = lifo.split_initial(built.1.tracked_unwrap(), built.0@,
                names.records, names.epochs, names.links, capacity, false);
            let tracked permits = lifo.take_slot_actors(&mut ready);
            let tracked head_rosters = lifo.take_head_startup(&mut ready);
            let tracked catalog = lifo.slot_actor_catalog();
            range_set_properties(0nat, capacity as nat);
            let ghost shared_owners = owners;
            let ghost allocated_view = built.0@;
            range_set_properties(0nat, 0nat);
            assert(Set::<nat>::range(0, 0) =~= Set::<nat>::empty());
            assert(lifo.slot_actor_capacity() == lifo.capacity());
            assert(lifo.backing_namespace() == base + 6);
        }
        let mut builder = verus_exec_expr! {
            HeadBuilder { lifo: &lifo, progress: Tracked(HeadProgress { owners, trace: Seq::empty(), initial_actors: Map::empty(), head_rosters }),
                view: Tracked(built.0), names: Ghost(names) }
        };
        proof_decl! {
            let ghost before_heads = builder;
            assert(builder.wf());
        }
        let (heads, _steps) = native::heads::<CLASSES>(&mut builder);
        proof_decl! {
            let ghost steps = _steps@;
            assert(steps[0] == before_heads);
            HeadBuilder::compose_steps(heads, steps, CLASSES as nat);
            assert(builder.progress@.owners == shared_owners);
            range_set_properties(CLASSES as nat, CLASSES as nat);
            assert(builder.progress@.head_rosters.pending() =~= Set::<nat>::empty());
            let ghost trace = builder.progress@.trace;
            let tracked HeadProgress { owners, initial_actors, head_rosters, trace: _ } = builder.progress.get();
            let tracked headed = builder.view.get();
            ThreadView::contains_trans(headed@, allocated_view, initial_view);
            let ghost headed_view = headed@;
            let tracked slot_start = (owners, headed);
            let tracked initialized;
        }
        let slots = {
            proof_with! { Ghost(names.credit), Ghost(names.bitmap), Ghost(lifo.link_directory()),
            Tracked(slot_start), Tracked(catalog), Tracked(permits) => Tracked(initialized) }
            ValueSlots::allocate(capacity)
        };
        proof! { ThreadView::contains_trans(initialized.0@, headed_view, initial_view); }
        if slots.is_err() {
            return {
                proof_decl! { let tracked failure = (initialized.0, None::<SizeClassPoolInitial>, Ghost(true)); }
                proof_with! { |= Tracked(failure) }
                Err(StorageError)
            };
        }
        let slots = slots.unwrap();
        proof_decl! {
            let ghost started_rosters = head_rosters;
            let tracked (actor_census, roster_access) = lifo.activate_actor_census_with_access(head_rosters, names.actor_census);
            let tracked (vault, access) = ValueVault::from_attachment(
                att_inst, att_attached, slots.identity(), slots.value_locations(),
                CLASSES as nat, roster_access, names.vault,
            );
        }
        let pool = verus_exec_expr! {
            Self {
                heads,
                lifo,
                slots,
                vault: Tracked(vault),
                default_startup: Tracked(None),
            }
        };
        proof_decl! {
            let tracked startup = SizeClassPoolInitial {
                initial_owners: shared_owners, banked: ready, issuer: initialized.1.tracked_unwrap(), initial_actors, head_rosters: started_rosters, actor_census,
                head_views: trace.map_values(|entry: (CachePadded<LifoHead>, ThreadView)| entry.1),
                access: Some(access),
            };
            assert forall|i: nat| i < CLASSES implies #[trigger] pool.class_starts_empty(i, base, initialized.0@, startup) by {
                assert(heads@[i as int] == trace[i as int].0);
                assert(startup.initial_actors[i].bound(lifo.slot_actor_id(), i, pool.class_head_identity(i).1, 0));
                ThreadView::contains_trans(initialized.0@, headed_view, trace[i as int].1);
            }
            assert forall|i: nat| i < CLASSES implies #[trigger] pool.class_head_ready(i, base) by {
                assert(heads@[i as int] == trace[i as int].0);
                assert(padded_inner(trace[i as int].0).uses(&lifo, names.links));
            }
            assert forall|i: nat| i < CLASSES implies #[trigger] pool.class_record_operations_ready(i, startup) by {
                assert(heads@[i as int] == trace[i as int].0);
                let head = padded_inner(trace[i as int].0);
                head.project_started_cohort_namespace(&lifo, trace[i as int].1, shared_owners,
                    names.links, names.heads, names.inline_epoch, false);
                assert(head.record_operations_ready(&lifo, startup.banked));
                assert(head.census_ready(&lifo, startup.actor_census));
            }
            assert(startup.initial_actors.dom() == Set::<nat>::range(0, CLASSES as nat));
            assert(startup.head_rosters.pending().is_empty());
            assert(startup.head_rosters.catalog() == lifo.slot_actor_id());
            assert(pool.heads_ready(base));
            assert(pool.started(max_entries, base, initialized.0@, startup));
            let tracked construction = (initialized.0, Some(startup), Ghost(true));
        }
        proof_with! { |= Tracked(construction) }
        Ok(pool)
    }
}
