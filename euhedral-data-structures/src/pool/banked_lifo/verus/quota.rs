// verus: proven
//! Record and epoch counts for an authenticated bitmap revision.

use vstd::prelude::*;
use vstd::set_lib::range_set_properties;

use super::super::BankedLifo;
use super::super::free_ids::{FreeIds, ceil_words};
use super::super::tagged::census::{CensusSource, CohortCensus};
use super::CohortRoots;
use super::backings::{
    AccountBook, BackingLedger, CountDebit, FirstPositionKind, MemberKey, RootPlan, SelectedRoot,
    same_member_units,
};
use super::debt_calls::DebtKey;
use super::epoch_charges::epoch_charges;
use super::id_model::OccupationId;
use super::inventory::{Revision, SweepResult, WordObservation, bitmap_inventory};
use super::rejected_records::RejectedKey;
use vstd::tokens::InstanceId;

verus! {

broadcast use range_set_properties;

/// A retry keeps the selector read by the census and the exact bounds
/// of the unsuccessful sweep. The changed endpoint pays for the attempt.
pub(in crate::pool::banked_lifo) type MissInterval = (
    CohortRoots::messages, bitmap_inventory::samples, bitmap_inventory::samples,
);

impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn captured(
        self, observed: MissInterval, sweep: SweepResult,
    ) -> bool {
        let end = if sweep.later.is_some() { sweep.later.unwrap() } else { sweep.first };
        &&& observed.0 == self.root() && observed.1 == self.records()
        &&& observed.2.instance_id() == observed.1.instance_id()
        &&& observed.2.key() == end.snapshot.revision
        &&& observed.2.value() == end.snapshot
    }
}

impl FreeIds {
    pub(in crate::pool::banked_lifo) proof fn retain_miss(
        &self, tracked from: &CohortCensus, tracked observed: &CohortRoots::messages,
        bound: usize, sweep: SweepResult, tracked inspected: &Map<nat, WordObservation>,
    ) -> (tracked evidence: MissInterval)
        requires
            self.wf(), from.root() == *observed, from.records().instance_id() == self.inventory_id(),
            0 < bound, self.missed(bound, ceil_words(bound as nat), *inspected),
            self.completed(bound, *inspected, sweep),
        ensures from.captured(evidence, sweep),
    {
        let length = ceil_words(bound as nat);
        assert(0 < length) by (nonlinear_arith)
            requires bound > 0, length == ceil_words(bound as nat),
                bound == 64 * (bound as nat / 64) + bound as nat % 64;
        let index = if sweep.later.is_some() { (length - 1) as nat } else { 0nat };
        self.missed_word(bound, length, *inspected, index);
        let tracked last = inspected.tracked_borrow(index);
        let end = if sweep.later.is_some() { sweep.later.unwrap() } else { sweep.first };
        assert(last.observed() == end);
        (observed.clone(), from.record_snapshot().clone(), last.snapshot.clone())
    }
}

impl CohortCensus {
    /// A sample-only RMW cannot change this identity.
    pub(in crate::pool::banked_lifo) open spec fn unchanged_since(self, earlier: CohortRoots::messages) -> bool {
        let old_root = earlier.value();
        let now = self.root().value();
        &&& now.word == old_root.word
        &&& now.identity == old_root.identity
        &&& now.publication == old_root.publication
    }

    pub(in crate::pool::banked_lifo) open spec fn retry_cause(
        self, records: &FreeIds, earlier: CohortRoots::messages, sweep: SweepResult,
    ) -> bool {
        let end = if sweep.later.is_some() { sweep.later.unwrap() } else { sweep.first };
        &&& self.root().instance_id() == earlier.instance_id()
        &&& self.root().key() >= earlier.key()
        &&& self.records().instance_id() == records.inventory_id()
        &&& FreeIds::follows_floor(self.records(), sweep.first)
        &&& {
            ||| !self.unchanged_since(earlier) && self.root().key() > earlier.key()
            ||| {
                &&& self.records().key() < end.snapshot.revision
                &&& end.inventory == records.inventory_id()
                &&& end.snapshot.change.is_some()
                &&& end.snapshot.change.unwrap().valid()
                &&& end.snapshot.change.unwrap().registered(records.capacity() as nat, records.locations())
            }
        }
    }
}

impl BankedLifo {
    proof fn progressed_sweep(
        &self, bound: usize, sweep: SweepResult, inspected: Map<nat, WordObservation>,
        start: bitmap_inventory::samples,
    )
        requires
            self.free_records.wf(), 0 < bound,
            self.free_records.missed(bound, ceil_words(bound as nat), inspected),
            self.free_records.completed(bound, inspected, sweep),
            sweep.witnessed(self.free_records.inventory_id(), bound as nat),
            start.key() < sweep.first.snapshot.revision
                || sweep.later.is_some() && start.key() < sweep.later.unwrap().snapshot.revision,
        ensures ({
            let end = if sweep.later.is_some() { sweep.later.unwrap() } else { sweep.first };
            &&& start.key() < end.snapshot.revision
            &&& end.inventory == self.free_records.inventory_id()
            &&& end.snapshot.change.is_some()
            &&& end.snapshot.change.unwrap().valid()
            &&& end.snapshot.change.unwrap().registered(self.free_records.capacity() as nat, self.free_records.locations())
        }),
    {
        let length = ceil_words(bound as nat);
        assert(length > 0) by (nonlinear_arith)
            requires bound > 0, length == ceil_words(bound as nat),
                bound == 64 * (bound as nat / 64) + bound as nat % 64;
        let index = if sweep.later.is_some() { (length - 1) as nat } else { 0nat };
        self.free_records.missed_word(bound, length, inspected, index);
        let end = if sweep.later.is_some() { sweep.later.unwrap() } else { sweep.first };
        assert(end == inspected[index].observed());
        assert(end.snapshot.revision > 0);
    }

    /// The roster was sampled after settling the old head. If it still
    /// described that head, a failed bounded scan crossed a real mutation.
    pub(in crate::pool::banked_lifo) proof fn explain_record_miss(
        &self, tracked census: &CohortCensus, source: CensusSource<'_>,
        earlier: CohortRoots::messages, pair: (u32, usize), expected: (u32, usize),
        available: u32, requester: Option<nat>, allocation: super::startup::RecordAllocation,
    )
        requires
            self.quota_layout(self.capacity()), 0 < available <= self.capacity(),
            self.encoding.valid(expected.0, expected.1), earlier.value().word == self.encoding.word(expected.0, expected.1),
            self.encoding.valid(pair.0, pair.1), census.root().value().word == self.encoding.word(pair.0, pair.1),
            available == expected.0 + (if requester.is_some() { 1int } else { 0int }),
            source.records == &self.free_records,
            census.at(source, census.head(), self.capacity(), pair.0, census.root()),
            earlier.instance_id() == census.root().instance_id(), earlier.key() <= census.root().key(),
            earlier.key() == census.root().key() ==> earlier.value() == census.root().value(),
            census.unchanged_since(earlier) ==> census.ready_to_allocate() && census.witnessed_roles(self.capacity()),
            requester.is_some() && census.unchanged_since(earlier) ==> {
                let actor = requester.unwrap();
                &&& actor < self.capacity() && !census.parked().dom().contains(actor)
                &&& !census.memberships().enrolled().dom().contains(actor)
                &&& census.charge((actor, 0nat)).is_none()
                &&& census.charge((actor, 1nat)).is_some() ==> census.charge((actor, 1nat)) == census.structural()
            },
            ({
                let bound = self.encoding.physical_bound(available) as usize;
                let sweep = allocation.sweep.unwrap();
                &&& allocation.sweep.is_some() && FreeIds::follows_floor(census.records(), sweep.first)
                &&& self.free_records.missed(bound, ceil_words(bound as nat), allocation.inspected)
                &&& self.free_records.completed(bound, allocation.inspected, sweep)
                &&& sweep.witnessed(self.free_records.inventory_id(), bound as nat)
            }),
        ensures census.retry_cause(&self.free_records, earlier, allocation.sweep.unwrap()),
    {
        if census.unchanged_since(earlier) {
            self.project_quota_layout(self.capacity());
            self.encoding.same_word(pair, expected);
            let sweep = allocation.sweep.unwrap();
            let (active, closing) = choose|active: Map<nat, (OccupationId, Option<OccupationId>)>,
                closing: Map<nat, (Option<OccupationId>, OccupationId)>|
                    #[trigger] census.installed_roles(self.capacity(), census.structural(), active, closing)
                        && closing.dom().subset_of(census.memberships().enrolled().dom());
            self.record_miss_advanced(census, source, census.head(), census.root(), available, requester,
                census.structural(), active, closing, sweep);
            self.progressed_sweep(self.encoding.physical_bound(available) as usize, sweep, allocation.inspected, census.records());
        }
    }
}


impl CohortCensus {
    /// A replacement can only leave its predecessor unpaid while that
    /// successor is still selected. Every subsequent displacement records
    /// the winner for the exact successor publication.
    proof fn replacement_bill(
        self, source: CensusSource<'_>, book: AccountBook, ledger: BackingLedger, capacity: u32, index: nat,
    )
        requires
            self.at(source, self.head(), capacity, self.available().len() as u32, self.root()),
            self.roles_at(book, ledger, capacity), self.payments_at(source, book),
            self.ready_to_allocate(), self.proposal_origin().installed().dom().contains(index),
            book.replacements.dom().contains(self.proposal_origin().installed()[index].identity.key()),
            !book.departures.dom().contains(self.proposal_origin().installed()[index].identity.key()),
        ensures self.billed(book, capacity, self.proposal_origin().installed()[index].occupation),
    {
        let installed = self.proposal_origin().installed()[index];
        let occupation = installed.occupation;
        let id = installed.identity.key();
        let swap = book.replacements[id];
        let following = book.plans[swap.successor];
        let key = swap.commit.key();
        let plan = book.plans[id];
        let debt = self.predecessors().ledger();
        assert(book.identifies(installed.identity));
        assert(book.traces(id, ledger));
        assert(swap.bills(following));
        assert(debt.origins.get(key) == Some(swap.commit.value()));
        let origin = swap.commit.value();
        origin.facts(key, source.debts.constant().0);
        let units = origin.units.unwrap();
        units.project_occupation();
        assert(units.occupation() == occupation);
        assert(Revision::of(self.records()).has_occupation(occupation));
        if !debt.paid.dom().contains(key) {
            assert(!book.winners.dom().contains(key));
            assert(book.traces(swap.successor, ledger));
            assert(!book.confirmed(following));
            assert(book.selected_at(swap.successor));
            assert(self.unpaid(following) == Some(occupation));
            self.selected_bill(book, ledger, capacity, swap.successor, occupation);
        } else if debt.paying.dom().contains(key) {
            assert(debt.paying[key].units == units);
            assert(self.retained(occupation));
            self.charge_retained(source, self.head(), capacity, self.root(), occupation);
        } else {
            assert(debt.discharged.dom().contains(key));
            assert(debt.discharged[key].units() == units);
            assert(book.covered(CountDebit::predecessor(units)));
            assert(CountDebit::predecessor(units) == CountDebit::structural(
                plan.allocation.publication, plan.allocation.principal(true)));
            self.paid_bill(source, book, ledger, capacity, index, true);
        }
    }

    proof fn occupation_bill(
        self, source: CensusSource<'_>, book: AccountBook, ledger: BackingLedger, capacity: u32, index: nat,
    )
        requires
            self.at(source, self.head(), capacity, self.available().len() as u32, self.root()),
            self.roles_at(book, ledger, capacity), self.payments_at(source, book),
            self.ready_to_allocate(), self.proposal_origin().installed().dom().contains(index),
        ensures self.billed(book, capacity, self.proposal_origin().installed()[index].occupation),
    {
        let installed = self.proposal_origin().installed()[index];
        let id = installed.identity.key();
        let occupation = installed.occupation;
        let plan = book.plans[id];
        assert(book.identifies(installed.identity));
        assert(book.traces(id, ledger));
        assert(Revision::of(self.records()).has_occupation(occupation));
        if book.departures.dom().contains(id) {
            let actor = book.departures[id].1;
            assert(plan.withdrawn(actor, book.retired_roots, ledger.first_positions));
            if plan.recorded(book.retired_roots) {
                let serial = choose|serial: nat| #[trigger] book.retired_roots.dom().contains(serial)
                    && plan.released(book.retired_roots[serial].0);
                let receipt = book.retired_roots[serial].0;
                assert(book.covered(receipt.principal()));
                assert(!book.accounts[plan.account].escrowed);
                self.paid_bill(source, book, ledger, capacity, index, false);
            } else {
                assert(ledger.first_positions.dom().contains(actor));
                assert(plan.charged(ledger.first_positions[actor]));
                assert(actor < capacity && !self.parked().dom().contains(actor));
                assert(self.eligible((actor, 0nat)));
                assert(self.charge((actor, 0nat)) == Some(occupation));
                assert(self.charged_outside_heads(capacity, occupation));
            }
        } else if book.replacements.dom().contains(id) {
            self.replacement_bill(source, book, ledger, capacity, index);
        } else {
            self.selected_bill(book, ledger, capacity, id, occupation);
        }
    }

    /// This is a property of the actual sampled head, without a
    /// separately supplied map of installed occupations.
    pub(in crate::pool::banked_lifo) open spec fn witnessed_roles(self, capacity: u32) -> bool {
        exists|active: Map<nat, (OccupationId, Option<OccupationId>)>, closing: Map<nat, (Option<OccupationId>, OccupationId)>|
            #[trigger] self.installed_roles(capacity, self.structural(), active, closing)
                && closing.dom().subset_of(self.memberships().enrolled().dom())
    }

    pub(in crate::pool::banked_lifo) proof fn bill_records(
        self, source: CensusSource<'_>, book: AccountBook, ledger: BackingLedger, capacity: u32,
    )
        requires
            self.at(source, self.head(), capacity, self.available().len() as u32, self.root()),
            self.roles_at(book, ledger, capacity), self.payments_at(source, book), self.ready_to_allocate(),
        ensures self.witnessed_roles(capacity),
    {
        let active = self.active_heads(book);
        let closing = self.closing_heads(book);
        assert forall|actor: nat| #[trigger] closing.dom().contains(actor) implies {
            &&& actor < capacity && !self.parked().dom().contains(actor)
            &&& closing[actor].0.is_some() && self.eligible((actor, 0nat))
                ==> self.charge((actor, 0nat)).is_none()
            &&& self.charge((actor, 1nat)).is_some()
                ==> self.charge((actor, 1nat)) == Some(closing[actor].1)
        } by {
            self.closer_bill(book, ledger, capacity, actor);
        }
        assert forall|head: nat| #[trigger] active.dom().contains(head) implies {
            &&& head != self.head().1
            &&& exists|actor: nat| actor < capacity && #[trigger] self.parked().get(actor) == Some(head)
        } by {
            assert(book.selected.dom().contains(head));
            assert(book.covers_head(head, self.head().0, capacity, self.parked(), ledger, self.memberships().enrolled(), self.raw_lanes()));
        }
        assert forall|index: nat| #[trigger] self.proposal_origin().installed().dom().contains(index)
            implies self.billed(book, capacity, self.proposal_origin().installed()[index].occupation) by {
            self.occupation_bill(source, book, ledger, capacity, index);
        }
        assert(self.installed_roles(capacity, self.structural(), active, closing));
        assert(closing.dom().subset_of(self.memberships().enrolled().dom()));
    }
}


impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn unpaid(self, plan: RootPlan) -> Option<OccupationId> {
        let key = plan.allocation.publication;
        if plan.owes && self.predecessors().live_outstanding(key) {
            self.predecessors().occupation(key)
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn active_heads(
        self, book: AccountBook,
    ) -> Map<nat, (OccupationId, Option<OccupationId>)> {
        Map::new(book.selected.dom().filter(|head: nat|
            head != self.head().1 && book.selected[head].pledge.1.is_none()),
            |head: nat| {
                let plan = book.selected[head].plan;
                (plan.allocation.occupation, self.unpaid(plan))
            })
    }

    pub(in crate::pool::banked_lifo) open spec fn closing_heads(
        self, book: AccountBook,
    ) -> Map<nat, (Option<OccupationId>, OccupationId)> {
        Map::new(self.memberships().enrolled().dom().filter(|id: nat| book.closer(book.closing_head(id), id)),
            |id: nat| {
                let plan = book.selected[book.closing_head(id)].plan;
                (self.unpaid(plan), plan.allocation.occupation)
            })
    }

    pub(in crate::pool::banked_lifo) open spec fn structural(self) -> Option<OccupationId> {
        let publication = self.root().value().publication;
        if publication.is_some() && Revision::of(self.records()).has_occupation(publication.unwrap().binding.occupation) {
            Some(publication.unwrap().binding.occupation)
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn ready_to_allocate(self) -> bool {
        let root = self.root().value();
        root.identity.is_some() ==> {
            &&& root.publication.is_some()
            &&& super::root_records::has_predecessor(root.publication.unwrap())
                ==> !self.predecessors().live_outstanding(root.identity.unwrap())
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn roles_at(
        self, book: AccountBook, ledger: BackingLedger, capacity: u32,
    ) -> bool {
        let head = self.head().1;
        let root = self.root().value();
        &&& book.sampled_roles(self.head().0, capacity, self.parked(), ledger,
            self.memberships().enrolled(), self.raw_lanes())
        &&& self.memberships().ledger() == ledger.counted_units()
        &&& self.memberships().projects(self.records(), capacity, self.parked())
        &&& self.predecessors().first_positions() == ledger.first_positions
        &&& book.selected.dom().contains(head) == root.identity.is_some()
        &&& root.identity.is_some() ==> {
            let plan = book.selected[head].plan;
            &&& root.publication.is_some()
            &&& plan.allocation.publication == root.identity.unwrap()
            &&& plan.allocation.occupation == root.publication.unwrap().binding.occupation
            &&& plan.owes == super::root_records::has_predecessor(root.publication.unwrap())
        }
        &&& forall|key: MemberKey| #[trigger] ledger.assigned.dom().contains(key) ==> {
            let original = ledger.assigned[key];
            Revision::of(self.records()).has_occupation(original.occupation()) ==> {
                if ledger.unit_of(key).is_some() {
                    &&& ledger.counted_units().dom().contains(key)
                    &&& same_member_units(original, ledger.counted_units()[key])
                } else {
                    book.covered(CountDebit::member_only(key, original))
                }
            }
        }
    }

    /// An appointed closer can only pay this publication. Its ordinary
    /// member charge, when live, already names the selected occupation.
    proof fn closer_bill(self, book: AccountBook, ledger: BackingLedger, capacity: u32, id: nat)
        requires self.roles_at(book, ledger, capacity), self.closing_heads(book).dom().contains(id),
        ensures
            id < capacity && !self.parked().dom().contains(id),
            self.closing_heads(book)[id].0.is_some() && self.eligible((id, 0nat)) ==> self.charge((id, 0nat)).is_none(),
            self.charge((id, 1nat)).is_some() ==> self.charge((id, 1nat)) == Some(self.closing_heads(book)[id].1),
    {
        let head = book.closing_head(id);
        let chosen = book.selected[head];
        let role = chosen.pledge.1.unwrap().value();
        let plan = chosen.plan;
        let key = role.member;
        let first = ledger.first_positions;
        assert(book.closer(head, id));
        assert(book.covers_head(head, self.head().0, capacity, self.parked(), ledger, self.memberships().enrolled(), self.raw_lanes()));
        if self.unpaid(plan).is_some() && first.dom().contains(id) {
            assert(first[id].actor.value() == super::slot_actors::ActorPhase::Closing(role));
            assert(first[id].kind == FirstPositionKind::Payment(role.publication));
            assert(!self.eligible((id, 0nat)));
        }
        if self.charge((id, 1nat)).is_some() {
            self.memberships().member_for_actor(self.records(), capacity, self.parked(), id);
            assert(book.plans.dom().contains(chosen.serial));
            assert(plan.enrolled(ledger.assigned));
            assert(plan.allocation.recipients().contains(key));
            assert(ledger.assigned.dom().contains(key));
            let original = ledger.assigned[key];
            let live = ledger.counted_units()[key];
            assert(live.occupation() == self.charge((id, 1nat)).unwrap());
            assert(ledger.unit_of(key).is_some());
            assert(same_member_units(original, live));
            plan.same_occupation(key, original, live);
        }
    }
}

impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn payments_at(
        self, source: CensusSource<'_>, book: AccountBook,
    ) -> bool {
        let sampled = self.proposal_origin();
        let debt = self.predecessors().ledger();
        let revision = Revision::of(self.records());
        &&& sampled.records() == self.records()
        &&& sampled.accounts() == book.accounts
        &&& sampled.installed_at_revision() && sampled.accounts_raw(self.raw_lanes())
        &&& self.predecessors().revision() == revision
        &&& debt.registered(source.debts.constant().0)
        &&& book.retirements_at(revision)
        &&& forall|index: nat| #[trigger] sampled.installed().dom().contains(index) ==>
            book.identifies(sampled.installed()[index].identity)
        &&& forall|serial: nat| #[trigger] book.replacements.dom().contains(serial) ==> {
            let swap = book.replacements[serial];
            let key = swap.commit.key();
            &&& debt.origins.get(key) == Some(swap.commit.value())
            &&& book.winners.dom().contains(key) ==> debt.paid.dom().contains(key)
        }
        &&& forall|key: DebtKey| #[trigger] debt.discharged.dom().contains(key) ==> {
            let units = debt.discharged[key].units();
            revision.has_occupation(units.occupation()) ==> book.covered(CountDebit::predecessor(units))
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn billed(self, book: AccountBook, capacity: u32, occupation: OccupationId) -> bool {
        let closing = self.closing_heads(book);
        let active = self.active_heads(book);
        ||| self.structural() == Some(occupation)
        ||| self.charged_outside_heads(capacity, occupation)
        ||| exists|actor: nat| #[trigger] closing.dom().contains(actor)
            && (closing[actor].0 == Some(occupation) || closing[actor].1 == occupation)
        ||| exists|head: nat| #[trigger] active.dom().contains(head)
            && (active[head].0 == occupation || active[head].1 == Some(occupation))
    }

    proof fn selected_bill(self, book: AccountBook, ledger: BackingLedger, capacity: u32, serial: nat, occupation: OccupationId)
        requires
            self.roles_at(book, ledger, capacity), self.ready_to_allocate(),
            book.plans.dom().contains(serial), book.selected_at(serial),
            Revision::of(self.records()).has_occupation(occupation),
            book.plans[serial].allocation.occupation == occupation || self.unpaid(book.plans[serial]) == Some(occupation),
        ensures self.billed(book, capacity, occupation),
    {
        let plan = book.plans[serial];
        let head = plan.head;
        if head == self.head().1 {
            assert(self.unpaid(plan).is_none());
            assert(self.structural() == Some(occupation));
        } else if book.selected[head].pledge.1.is_some() {
            let id = book.selected[head].pledge.1.unwrap().value().actor;
            assert(book.covers_head(head, self.head().0, capacity, self.parked(), ledger, self.memberships().enrolled(), self.raw_lanes()));
            assert(book.closing_head(id) == head);
            assert(self.closing_heads(book).dom().contains(id));
        } else {
            assert(self.active_heads(book).dom().contains(head));
        }
    }

    /// A completed structural debit leaves a live occupation only while
    /// a reader still holds a raw pin or a counted enrollment.
    proof fn paid_bill(
        self, source: CensusSource<'_>, book: AccountBook, ledger: BackingLedger, capacity: u32,
        index: nat, extended: bool,
    )
        requires
            self.at(source, self.head(), capacity, self.available().len() as u32, self.root()),
            self.roles_at(book, ledger, capacity), self.payments_at(source, book),
            self.proposal_origin().installed().dom().contains(index),
            ({
                let installed = self.proposal_origin().installed()[index];
                let plan = book.plans[installed.identity.key()];
                let row = book.accounts[plan.account];
                &&& row.escrowed ==> extended
                &&& book.paid[row.publication].principal >= plan.allocation.principal(extended)
            }),
        ensures self.charged_outside_heads(capacity, self.proposal_origin().installed()[index].occupation),
    {
        let installed = self.proposal_origin().installed()[index];
        let id = installed.identity.key();
        let plan = book.plans[id];
        let row = book.accounts[plan.account];
        let paid = book.paid[row.publication];
        assert(book.identifies(installed.identity));
        assert(book.traces(id, ledger));
        let revision = Revision::of(self.records());
        assert(revision.has_occupation(row.occupation));
        assert forall|key: MemberKey| #[trigger] ledger.assigned.dom().contains(key) implies {
            let original = ledger.assigned[key];
            original.occupation() == row.occupation && (original.publication.instance_id(), original.birth) == row.publication ==> {
                if ledger.unit_of(key).is_some() {
                    &&& ledger.counted_units().dom().contains(key)
                    &&& same_member_units(original, ledger.counted_units()[key])
                } else {
                    paid.covers(CountDebit::member_only(key, original))
                }
            }
        } by {
            CountDebit::expose_member(key, ledger.assigned[key]);
        }
        plan.retained(row, paid, extended, ledger, revision);
        if !row.raw.is_empty() {
            self.retained_by_raw(index, source, self.head(), capacity, self.root());
        } else {
            assert(self.retained(row.occupation));
            self.charge_retained(source, self.head(), capacity, self.root(), row.occupation);
        }
    }
}


pub(in crate::pool::banked_lifo) open spec fn record_positions(actors: Set<nat>) -> Set<(nat, nat)> {
    actors.map(|actor: nat| (actor, 0nat)) + actors.map(|actor: nat| (actor, 1nat))
}

proof fn subset_count<T>(smaller: Set<T>, larger: Set<T>)
    requires smaller.subset_of(larger),
    ensures smaller.len() <= larger.len(),
{
    let membership = |element: T| smaller.contains(element);
    larger.lemma_len_filter(membership);
    assert(larger.filter(membership) =~= smaller);
}

pub(in crate::pool::banked_lifo) proof fn count_remaining<T>(all: Set<T>, excluded: Set<T>)
    requires excluded.subset_of(all),
    ensures all.difference(excluded).len() + excluded.len() == all.len(),
    decreases excluded.len(),
{
    if excluded.is_empty() {
        assert(all.difference(excluded) =~= all);
    } else {
        let element = excluded.choose();
        let remaining = all.remove(element);
        let excluded_tail = excluded.remove(element);
        count_remaining(remaining, excluded_tail);
        assert(remaining.difference(excluded_tail) =~= all.difference(excluded));
    }
}

proof fn count_record_positions(actors: Set<nat>)
    ensures record_positions(actors).len() == 2 * actors.len(),
    decreases actors.len(),
{
    if actors.is_empty() {
        assert(record_positions(actors) =~= Set::<(nat, nat)>::empty());
    } else {
        let actor = actors.choose();
        let remaining = actors.remove(actor);
        let positions = record_positions(remaining);
        count_record_positions(remaining);
        assert(!positions.contains((actor, 0nat)) && !positions.contains((actor, 1nat)));
        assert(record_positions(actors) =~= positions.insert((actor, 0nat)).insert((actor, 1nat)));
    }
}

proof fn record_position_present(actors: Set<nat>, position: (nat, nat))
    requires actors.contains(position.0), position.1 < 2,
    ensures record_positions(actors).contains(position),
{
    if position.1 == 0 {
        let first = |actor: nat| (actor, 0nat);
        actors.lemma_map_contains(first, position);
        assert(first(position.0) == position);
    } else {
        let second = |actor: nat| (actor, 1nat);
        actors.lemma_map_contains(second, position);
        assert(second(position.0) == position);
    }
}

pub(in crate::pool::banked_lifo) open spec fn record_accounts(
    occupied: Set<nat>, structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
) -> bool {
    &&& accounts.is_injective()
    &&& if structural.is_some() {
        &&& occupied.contains(structural.unwrap())
        &&& accounts.dom() == occupied.remove(structural.unwrap())
    } else {
        accounts.dom() == occupied
    }
}

/// A rejected row is billable at this revision while its exact bitmap occupation is live.
pub(in crate::pool::banked_lifo) open spec fn sampled_rejection(census: CohortCensus, key: RejectedKey) -> bool {
    census.rejected().dom().contains(key)
        && Revision::of(census.records()).has_occupation(census.rejected()[key].binding.occupation)
}

pub(in crate::pool::banked_lifo) open spec fn sampled_rejected_payer(census: CohortCensus, actor: nat) -> bool {
    let lanes = census.raw_lanes();
    &&& lanes.dom().contains(actor)
    &&& sampled_rejection(census, lanes[actor].origin)
    &&& census.rejected()[lanes[actor].origin].payers().contains(actor)
}

pub(in crate::pool::banked_lifo) proof fn rejected_positions(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, available: u32, root: CohortRoots::messages,
) -> (positions: Map<(nat, nat), OccupationId>)
    requires census.at(source, head, capacity, available, root),
    ensures
        positions.dom().subset_of(record_positions(Set::<nat>::range(0, capacity as nat).difference(census.available()))),
        forall|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
            <==> payer.1 == 1 && sampled_rejected_payer(*census, payer.0),
        forall|payer: (nat, nat)| positions.dom().contains(payer) ==> {
            let key = census.raw_lanes()[payer.0].origin;
            &&& #[trigger] positions[payer] == census.rejected()[key].binding.occupation
            &&& positions[payer] == census.raw_lanes()[payer.0].occupation
            &&& Revision::of(census.records()).has_occupation(positions[payer])
        },
        forall|key: RejectedKey| #[trigger] sampled_rejection(*census, key) ==>
            exists|actor: nat| #[trigger] positions.dom().contains((actor, 1nat))
                && census.raw_lanes().get(actor) == Some(census.rejected()[key].lane())
                && census.rejected()[key].payers().contains(actor)
                && positions[(actor, 1nat)] == census.rejected()[key].binding.occupation,
{
    let lanes = census.raw_lanes();
    let billable = lanes.dom().filter(|actor: nat| sampled_rejected_payer(*census, actor));
    let second = |actor: nat| (actor, 1nat);
    let positions = Map::new(billable.map(second), |payer: (nat, nat)| {
        census.rejected()[lanes[payer.0].origin].binding.occupation
    });
    assert forall|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
        <==> payer.1 == 1 && sampled_rejected_payer(*census, payer.0) by {
        billable.lemma_map_contains(second, payer);
        if positions.dom().contains(payer) {
            let actor = choose|actor: nat| billable.contains(actor) && #[trigger] second(actor) == payer;
            assert(payer == (actor, 1nat));
            assert(sampled_rejected_payer(*census, actor));
        } else if payer.1 == 1 && sampled_rejected_payer(*census, payer.0) {
            assert(billable.contains(payer.0));
            assert(second(payer.0) == payer);
        }
    }
    let allowed = Set::<nat>::range(0, capacity as nat).difference(census.available());
    assert forall|payer: (nat, nat)| #[trigger] positions.dom().contains(payer) implies {
        &&& record_positions(allowed).contains(payer)
        &&& positions[payer] == census.rejected()[lanes[payer.0].origin].binding.occupation
        &&& positions[payer] == lanes[payer.0].occupation
        &&& Revision::of(census.records()).has_occupation(positions[payer])
    } by {
        let actor = payer.0;
        assert(sampled_rejected_payer(*census, actor));
        let key = lanes[actor].origin;
        assert(census.rejected()[key].payers().contains(actor));
        assert(lanes[actor] == census.rejected()[key].lane());
        assert(allowed.contains(actor));
        record_position_present(allowed, payer);
        assert(positions[payer] == census.rejected()[lanes[actor].origin].binding.occupation);
    }
    assert forall|key: RejectedKey| #[trigger] sampled_rejection(*census, key) implies
        exists|actor: nat| #[trigger] positions.dom().contains((actor, 1nat))
            && lanes.get(actor) == Some(census.rejected()[key].lane()) && census.rejected()[key].payers().contains(actor)
            && positions[(actor, 1nat)] == census.rejected()[key].binding.occupation by {
        let row = census.rejected()[key];
        assert(row.valid(key));
        let actor = row.payer(key);
        assert(lanes.get(actor) == Some(census.rejected()[key].lane()));
        assert(sampled_rejected_payer(*census, actor));
        let payer = second(actor);
        assert(positions.dom().contains(payer));
        assert(positions[payer] == row.binding.occupation);
    }
    positions
}

/// A rejected record and a surviving raw reference use the same canonical second position.
pub(in crate::pool::banked_lifo) proof fn rejected_charge_matches_raw_remainder(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, available: u32, root: CohortRoots::messages, debt: DebtKey, actor: nat,
)
    requires
        census.at(source, head, capacity, available, root),
        sampled_rejected_payer(*census, actor),
        census.raw_remainder_position(debt, actor).is_some(),
    ensures
        census.raw_remainder_position(debt, actor) == Some(((actor, 1nat),
            census.rejected()[census.raw_lanes()[actor].origin].binding.occupation)),
{
    let charges = rejected_positions(census, source, head, capacity, available, root);
    let position = (actor, 1nat);
    assert(charges.dom().contains(position));
    census.project_raw_remainder(source, head, capacity, available, root, debt, actor);
    assert(charges[position] == census.raw_remainder_position(debt, actor).unwrap().1);
}

/// The paying helper holds its first position through predecessor settlement.
pub(in crate::pool::banked_lifo) proof fn live_payment_position(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, available: u32, root: CohortRoots::messages, key: DebtKey,
)
    requires
        census.at(source, head, capacity, available, root),
        census.predecessors().payment_position(key).is_some(),
    ensures
        record_positions(Set::<nat>::range(0, capacity as nat).difference(census.available()))
            .contains(census.predecessors().payment_position(key).unwrap().0),
        Revision::of(census.records()).has_occupation(census.predecessors().payment_position(key).unwrap().1),
        !census.proposals().dom().contains(census.predecessors().payment_position(key).unwrap().0),
{
    census.payment_position_excludes_proposal(source, head, capacity, available, root, key);
    let predecessors = census.predecessors();
    predecessors.project(root, census.records(), source.debts.constant());
    predecessors.project_payment_position(key, head.0, capacity, census.parked());
    let position = predecessors.payment_position(key).unwrap().0;
    let allowed = Set::<nat>::range(0, capacity as nat).difference(census.available());
    assert(allowed.contains(position.0));
    record_position_present(allowed, position);
}

/// An actor has one proposal or payment position and one raw or member position.
/// The bitmap can already have recycled a position's old generation.
impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn charge(self, payer: (nat, nat)) -> Option<OccupationId> {
        let first = self.predecessors().first_positions();
        let raw = self.raw_lanes();
        let entry = if payer.1 == 0 {
            if first.dom().contains(payer.0) { Some(first[payer.0].occupation) } else { None }
        } else if raw.dom().contains(payer.0) {
            Some(raw[payer.0].occupation)
        } else {
            self.second_position(payer.0)
        };
        if entry.is_some() && Revision::of(self.records()).has_occupation(entry.unwrap()) {
            entry
        } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn positions(
        self, capacity: u32, excluded: Set<nat>,
    ) -> Map<(nat, nat), OccupationId> {
        let actors = Set::<nat>::range(0, capacity as nat).difference(excluded);
        let positions = record_positions(actors);
        Map::new(positions.filter(|p: (nat, nat)| self.charge(p).is_some()),
            |p: (nat, nat)| self.charge(p).unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn charge_at(
        self, capacity: u32, excluded: Set<nat>, payer: (nat, nat),
    )
        requires payer.0 < capacity, payer.1 < 2, !excluded.contains(payer.0),
        ensures self.positions(capacity, excluded).get(payer) == self.charge(payer),
    {
        let actors = Set::<nat>::range(0, capacity as nat).difference(excluded);
        record_position_present(actors, payer);
    }

    pub(in crate::pool::banked_lifo) proof fn member_charge(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, actor: nat,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.second_position(actor).is_some(),
        ensures
            self.positions(capacity, self.available()).get((actor, 1nat)) == self.second_position(actor),
    {
        self.project_second_position(capacity, actor);
        self.charge_at(capacity, self.available(), (actor, 1nat));
    }

    pub(in crate::pool::banked_lifo) proof fn payment_charge(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, key: DebtKey,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.predecessors().payment_position(key).is_some(),
        ensures ({
            let paid = self.predecessors().payment_position(key).unwrap();
            self.positions(capacity, self.available()).get(paid.0) == Some(paid.1)
        }),
    {
        let bills = self.predecessors();
        bills.project(root, self.records(), source.debts.constant());
        bills.project_payment_position(key, head.0, capacity, self.parked());
        let paid = bills.payment_position(key).unwrap();
        assert(bills.ledger().paying.dom().contains(key));
        assert(bills.ledger().paying[key].units == bills.ledger().origins[key].units.unwrap());
        self.charge_at(capacity, self.available(), paid.0);
    }

    pub(in crate::pool::banked_lifo) proof fn proposal_charge(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, actor: nat,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.proposal_origin().positions().dom().contains((actor, 0nat)),
        ensures
            self.positions(capacity, self.available()).get((actor, 0nat))
                == Some(self.proposal_origin().positions()[(actor, 0nat)]),
    {
        self.project_proposals(self.proposal_book(), capacity);
        self.charge_at(capacity, self.available(), (actor, 0nat));
    }
}

/// The census charges every proposal and every live rejection, including a
/// rejection whose final raw decrement is still returning the bitmap bit.
pub(in crate::pool::banked_lifo) proof fn noninstalled_charges(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, root: CohortRoots::messages,
)
    requires census.at(source, head, capacity, census.available().len() as u32, root),
    ensures
        census.positions(capacity, census.available()).dom().subset_of(
            record_positions(Set::<nat>::range(0, capacity as nat).difference(census.available()))),
        forall|index: nat| #[trigger] census.records().value().occupied.contains(index)
            && !census.proposal_origin().installed().dom().contains(index) ==> {
            let positions = census.positions(capacity, census.available());
            &&& census.charged_outside_heads(capacity, OccupationId {
                inventory: census.records().instance_id(), index, birth: census.records().value().occupations[index],
            })
            &&& exists|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
                && positions[payer] == (OccupationId {
                    inventory: census.records().instance_id(), index, birth: census.records().value().occupations[index],
                })
        },
{
    census.project_proposals(census.proposal_book(), capacity);
    let records = census.records();
    let origin = census.proposal_origin();
    let positions = census.positions(capacity, census.available());
    let rejections = rejected_positions(census, source, head, capacity, census.available().len() as u32, root);
    assert forall|index: nat| #[trigger] records.value().occupied.contains(index)
        && !origin.installed().dom().contains(index) implies {
        &&& census.charged_outside_heads(capacity, OccupationId {
            inventory: records.instance_id(), index, birth: records.value().occupations[index],
        })
        &&& exists|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
            && positions[payer] == (OccupationId {
                inventory: records.instance_id(), index, birth: records.value().occupations[index],
            })
    } by {
        let occupation = OccupationId { inventory: records.instance_id(), index, birth: records.value().occupations[index] };
        assert(origin.has_role(index, census.rejected()));
        if exists|actor: nat| #[trigger] origin.positions().dom().contains((actor, 0nat))
            && origin.positions()[(actor, 0nat)] == occupation {
            let actor = choose|actor: nat| #[trigger] origin.positions().dom().contains((actor, 0nat))
                && origin.positions()[(actor, 0nat)] == occupation;
            census.proposal_charge(source, head, capacity, root, actor);
            assert(positions.dom().contains((actor, 0nat)));
            assert(!census.parked().dom().contains(actor));
            assert(census.charge((actor, 0nat)) == Some(occupation));
            assert(census.eligible((actor, 0nat)));
        } else {
            let key = choose|key: RejectedKey| #[trigger] census.rejected().dom().contains(key)
                && census.rejected()[key].binding.occupation == occupation;
            assert(sampled_rejection(*census, key));
            let actor = choose|actor: nat| #[trigger] rejections.dom().contains((actor, 1nat))
                && census.raw_lanes().get(actor) == Some(census.rejected()[key].lane())
                && census.rejected()[key].payers().contains(actor)
                && rejections[(actor, 1nat)] == occupation;
            assert(census.raw_lanes().dom().contains(actor));
            assert(census.raw_lanes()[actor].occupation == occupation);
            census.charge_at(capacity, census.available(), (actor, 1nat));
            assert(positions.dom().contains((actor, 1nat)));
            assert(!census.parked().dom().contains(actor));
            assert(census.charge((actor, 1nat)) == Some(occupation));
        }
    }
}

/// Occupations charged to open heads use the two positions of a parked
/// actor of that head. A closing actor has the same record as its member
/// and can cover the predecessor until the exchange has a winner.
impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn bill(
        self, active: Map<nat, (OccupationId, Option<OccupationId>)>,
        closing: Map<nat, (Option<OccupationId>, OccupationId)>, payer: (nat, nat),
    ) -> Option<OccupationId> {
        if self.parked().dom().contains(payer.0) {
            let head = self.parked()[payer.0];
            if !active.dom().contains(head) {
                None
            } else if payer.1 == 0 {
                Some(active[head].0)
            } else {
                active[head].1
            }
        } else if closing.dom().contains(payer.0) && payer.1 == 1 {
            Some(closing[payer.0].1)
        } else if closing.dom().contains(payer.0) && payer.1 == 0 && closing[payer.0].0.is_some() {
            closing[payer.0].0
        } else {
            self.charge(payer)
        }
    }

    /// Payment positions are charged only with their ledger entry. A
    /// closer can reserve its first position for the still-unpaid debt.
    pub(in crate::pool::banked_lifo) open spec fn eligible(self, payer: (nat, nat)) -> bool {
        let first = self.predecessors().first_positions();
        payer.1 != 0 || !first.dom().contains(payer.0) || match first[payer.0].kind {
            FirstPositionKind::Payment(key) => self.predecessors().ledger().paid.dom().contains(key),
            _ => true,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn charged_outside_heads(
        self, capacity: u32, occupation: OccupationId,
    ) -> bool {
        exists|payer: (nat, nat)| {
            &&& payer.0 < capacity && payer.1 < 2
            &&& !self.parked().dom().contains(payer.0) && self.eligible(payer)
            &&& #[trigger] self.charge(payer) == Some(occupation)
        }
    }

    /// Support that survives replacement of the head.
    pub(in crate::pool::banked_lifo) open spec fn retained(self, occupation: OccupationId) -> bool {
        let counted = self.memberships().ledger();
        let paying = self.predecessors().ledger().paying;
        let raw = self.raw_lanes();
        ||| exists|actor: nat| #[trigger] raw.dom().contains(actor) && raw[actor].occupation == occupation
        ||| exists|member: MemberKey| #[trigger] counted.dom().contains(member)
            && counted[member].occupation() == occupation
        ||| exists|key: DebtKey| #[trigger] paying.dom().contains(key)
            && paying[key].units.occupation() == occupation
    }

    pub(in crate::pool::banked_lifo) proof fn retained_by_raw(
        self, index: nat, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, root: CohortRoots::messages,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.proposal_origin().installed().dom().contains(index),
            !self.proposal_origin().accounts()[self.proposal_origin().installed()[index].identity.value().2].raw.is_empty(),
        ensures self.charged_outside_heads(capacity, self.proposal_origin().installed()[index].occupation),
    {
        let origin = self.proposal_origin();
        let role = origin.installed()[index];
        let actors = origin.accounts()[role.identity.value().2].raw;
        let actor = actors.choose();
        self.project_proposals(self.proposal_book(), capacity);
        assert(origin.installed_at_revision());
        assert(origin.lane_at(index, actor, self.raw_lanes()));
        assert(self.retained(role.occupation));
        self.charge_retained(source, head, capacity, root, role.occupation);
    }

    pub(in crate::pool::banked_lifo) proof fn charge_retained(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        root: CohortRoots::messages, occupation: OccupationId,
    )
        requires
            self.at(source, head, capacity, self.available().len() as u32, root),
            self.retained(occupation), Revision::of(self.records()).has_occupation(occupation),
        ensures self.charged_outside_heads(capacity, occupation),
    {
        let counted = self.memberships().ledger();
        let raw = self.raw_lanes();
        if exists|actor: nat| #[trigger] raw.dom().contains(actor) && raw[actor].occupation == occupation {
            let actor = choose|actor: nat| #[trigger] raw.dom().contains(actor) && raw[actor].occupation == occupation;
            assert(Set::<nat>::range(0, capacity as nat).contains(actor));
            assert(!self.parked().dom().contains(actor));
            assert(self.charge((actor, 1nat)) == Some(occupation));
        } else if exists|member: MemberKey| #[trigger] counted.dom().contains(member)
            && counted[member].occupation() == occupation {
            let member = choose|member: MemberKey| #[trigger] counted.dom().contains(member)
                && counted[member].occupation() == occupation;
            let actor = self.project_counted(capacity, member);
            assert(self.charge((actor, 1nat)) == Some(occupation));
        } else {
            let bills = self.predecessors();
            let paying = bills.ledger().paying;
            let key = choose|key: DebtKey| #[trigger] paying.dom().contains(key)
                && paying[key].units.occupation() == occupation;
            bills.project(root, self.records(), source.debts.constant());
            bills.project_payment_position(key, head.0, capacity, self.parked());
            paying[key].units.project_occupation();
            assert(bills.live_payment(key));
            assert(bills.ledger().paid.dom().contains(key));
            let actor = paying[key].actor.unwrap().key();
            assert(self.charge((actor, 0nat)) == Some(occupation));
            assert(self.eligible((actor, 0nat)));
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn installed_roles(
        self, capacity: u32, structural: Option<OccupationId>,
        active: Map<nat, (OccupationId, Option<OccupationId>)>, closing: Map<nat, (Option<OccupationId>, OccupationId)>,
    ) -> bool {
        &&& structural.is_some() ==> Revision::of(self.records()).has_occupation(structural.unwrap())
        &&& forall|actor: nat| #[trigger] closing.dom().contains(actor) ==> {
            &&& actor < capacity && !self.parked().dom().contains(actor)
            &&& closing[actor].0.is_some() && self.eligible((actor, 0nat))
                ==> self.charge((actor, 0nat)).is_none()
            &&& self.charge((actor, 1nat)).is_some()
                ==> self.charge((actor, 1nat)) == Some(closing[actor].1)
        }
        &&& forall|head: nat| #[trigger] active.dom().contains(head) ==> {
            &&& head != self.head().1
            &&& exists|actor: nat| actor < capacity && #[trigger] self.parked().get(actor) == Some(head)
        }
        &&& forall|index: nat| #[trigger] self.proposal_origin().installed().dom().contains(index) ==> {
            let occupation = self.proposal_origin().installed()[index].occupation;
            ||| Some(occupation) == structural
            ||| self.charged_outside_heads(capacity, occupation)
            ||| exists|actor: nat| #[trigger] closing.dom().contains(actor)
                && (closing[actor].0 == Some(occupation) || closing[actor].1 == occupation)
            ||| exists|head: nat| #[trigger] active.dom().contains(head)
                && (active[head].0 == occupation || active[head].1 == Some(occupation))
        }
    }

    proof fn bill_occupant(
        self, capacity: u32, structural: Option<OccupationId>, occupation: OccupationId,
        active: Map<nat, (OccupationId, Option<OccupationId>)>, closing: Map<nat, (Option<OccupationId>, OccupationId)>,
    ) -> (payer: (nat, nat))
        requires
            self.installed_roles(capacity, structural, active, closing),
            Some(occupation) != structural,
            self.available() == super::slot_actors::members_of(self.parked(), self.head().1),
            self.charged_outside_heads(capacity, occupation)
                || self.proposal_origin().installed().get(occupation.index).is_some()
                    && self.proposal_origin().installed()[occupation.index].occupation == occupation,
        ensures
            payer.0 < capacity && payer.1 < 2 && !self.available().contains(payer.0),
            self.bill(active, closing, payer) == Some(occupation),
    {
        if self.charged_outside_heads(capacity, occupation) {
            choose|p: (nat, nat)| p.0 < capacity && p.1 < 2
                && !self.parked().dom().contains(p.0) && self.eligible(p) && #[trigger] self.charge(p) == Some(occupation)
        } else if exists|actor: nat| #[trigger] closing.dom().contains(actor)
                && (closing[actor].0 == Some(occupation) || closing[actor].1 == occupation) {
            let actor = choose|actor: nat| #[trigger] closing.dom().contains(actor)
                && (closing[actor].0 == Some(occupation) || closing[actor].1 == occupation);
            assert(closing.dom().contains(actor));
            (actor, if closing[actor].1 == occupation { 1nat } else { 0nat })
        } else {
            assert(self.proposal_origin().installed().dom().contains(occupation.index));
            let head = choose|h: nat| #[trigger] active.dom().contains(h)
                && (active[h].0 == occupation || active[h].1 == Some(occupation));
            let actor = choose|actor: nat| actor < capacity && #[trigger] self.parked().get(actor) == Some(head);
            assert(self.parked()[actor] == head && !self.available().contains(actor));
            (actor, if active[head].0 == occupation { 0nat } else { 1nat })
        }
    }
}

/// The requesting push holds a slot outside the available roster. Its
/// validation pin, if present, names the structural record itself.
pub(in crate::pool::banked_lifo) proof fn record_bills(
    tracked census: &CohortCensus, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
    capacity: u32, root: CohortRoots::messages, requester: Option<nat>, structural: Option<OccupationId>,
    active: Map<nat, (OccupationId, Option<OccupationId>)>, closing: Map<nat, (Option<OccupationId>, OccupationId)>,
) -> (bills: Map<(nat, nat), OccupationId>)
    requires
        census.at(source, head, capacity, census.available().len() as u32, root),
        census.installed_roles(capacity, structural, active, closing),
        requester.is_some() ==> {
            let actor = requester.unwrap();
            &&& actor < capacity && !census.parked().dom().contains(actor)
            &&& !closing.dom().contains(actor) && census.charge((actor, 0nat)).is_none()
            &&& census.charge((actor, 1nat)).is_some() ==> census.charge((actor, 1nat)) == structural
        },
    ensures
        ({
            let excluded = if requester.is_some() { census.available().insert(requester.unwrap()) } else { census.available() };
            let charges = record_positions(Set::<nat>::range(0, capacity as nat).difference(excluded));
            let spare = if structural.is_some() { Some(structural.unwrap().index) } else { None };
            &&& bills.dom().subset_of(charges)
            &&& covers_occupations(Revision::of(census.records()), spare, bills)
        }),
{
    noninstalled_charges(census, source, head, capacity, root);
    census.project_proposals(census.proposal_book(), capacity);
    let records = census.records();
    let occupied = records.value().occupied;
    let excluded = if requester.is_some() { census.available().insert(requester.unwrap()) } else { census.available() };
    let actors = Set::<nat>::range(0, capacity as nat).difference(excluded);
    let allowed = record_positions(actors);
    let spare = if structural.is_some() { Some(structural.unwrap().index) } else { None };
    let charges = Map::new(allowed.filter(|p: (nat, nat)| census.bill(active, closing, p).is_some()),
        |p: (nat, nat)| census.bill(active, closing, p).unwrap());
    assert forall|index: nat| #[trigger] occupied.contains(index) && Some(index) != spare implies
        exists|p: (nat, nat)| #[trigger] charges.dom().contains(p)
            && charges[p] == (OccupationId {
                inventory: records.instance_id(), index, birth: records.value().occupations[index],
            }) by {
        let occupation = OccupationId { inventory: records.instance_id(), index, birth: records.value().occupations[index] };
        let roles = census.proposal_origin().installed();
        if roles.dom().contains(index) {
            assert(census.proposal_origin().installed_at_revision());
            assert(roles[index].occupation == occupation);
        } else {
            assert(census.charged_outside_heads(capacity, occupation));
        }
        let payer = census.bill_occupant(capacity, structural, occupation, active, closing);
        if Some(payer.0) == requester {
            assert(payer.1 == 0 || payer.1 == 1);
            assert(false);
        }
        record_position_present(actors, payer);
        assert(charges.dom().contains(payer));
    }
    charges
}

pub(in crate::pool::banked_lifo) open spec fn covers_occupations(
    sample: Revision, structural: Option<nat>, positions: Map<(nat, nat), OccupationId>,
) -> bool {
    &&& structural.is_some() ==> sample.snapshot.occupied.contains(structural.unwrap())
    &&& forall|id: nat| #[trigger] sample.snapshot.occupied.contains(id) && Some(id) != structural ==>
        exists|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
            && positions[payer] == (OccupationId {
                inventory: sample.inventory, index: id, birth: sample.snapshot.occupations[id],
            })
}

/// Choose one payer for each billed occupation at this sampled revision.
pub(in crate::pool::banked_lifo) proof fn account_live_positions(
    tracked sample: &bitmap_inventory::samples, structural: Option<nat>,
    positions: Map<(nat, nat), OccupationId>,
) -> (accounts: Map<nat, (nat, nat)>)
    requires
        sample.value().valid(),
        covers_occupations(Revision::of(*sample), structural, positions),
    ensures
        record_accounts(sample.value().occupied, structural, accounts),
        accounts.values().subset_of(positions.dom()),
        forall|id: nat| #[trigger] accounts.dom().contains(id) ==>
            positions[accounts[id]] == (OccupationId {
                inventory: sample.instance_id(), index: id, birth: sample.value().occupations[id],
            }),
{
    let snapshot = sample.value();
    let billed = if structural.is_some() {
        snapshot.occupied.remove(structural.unwrap())
    } else {
        snapshot.occupied
    };
    let choose_payer = |id: nat| choose|payer: (nat, nat)| #[trigger] positions.dom().contains(payer)
        && positions[payer] == (OccupationId { inventory: sample.instance_id(), index: id, birth: snapshot.occupations[id] });
    let accounts = Map::new(billed, choose_payer);
    assert(accounts.dom() =~= billed);
    assert forall|id: nat| #[trigger] accounts.dom().contains(id) implies {
        &&& positions.dom().contains(accounts[id])
        &&& positions[accounts[id]] == (OccupationId {
            inventory: sample.instance_id(), index: id, birth: snapshot.occupations[id],
        })
    } by {
        assert(snapshot.occupied.contains(id) && Some(id) != structural);
        assert(accounts[id] == choose_payer(id));
    }
    assert forall|a: nat, b: nat| accounts.dom().contains(a) && accounts.dom().contains(b)
        && #[trigger] accounts[a] == #[trigger] accounts[b] implies a == b by {
        assert(positions[accounts[a]].index == a && positions[accounts[b]].index == b);
    }
    assert(accounts.values().subset_of(positions.dom())) by {
        assert forall|payer: (nat, nat)| #[trigger] accounts.values().contains(payer)
            implies positions.dom().contains(payer) by {
            let id = choose|id: nat| accounts.dom().contains(id) && #[trigger] accounts[id] == payer;
            assert(positions.dom().contains(accounts[id]));
        }
    }
    accounts
}

proof fn count_records(
    occupied: Set<nat>, structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
    positions: Set<(nat, nat)>,
)
    requires record_accounts(occupied, structural, accounts), accounts.values().subset_of(positions),
    ensures occupied.len() <= positions.len() + if structural.is_some() { 1nat } else { 0nat },
{
    accounts.lemma_injective_values_len();
    subset_count(accounts.values(), positions);
}

pub(in crate::pool::banked_lifo) open spec fn occupied_prefix(
    occupied: Set<nat>, cutoff: nat,
) -> Set<nat> {
    occupied.intersect(Set::<nat>::range(0, cutoff))
}

proof fn prefix_has_room(occupied: Set<nat>, cutoff: nat)
    requires occupied.len() < cutoff,
    ensures
        occupied_prefix(occupied, cutoff).len() < cutoff,
        exists|id: nat| id < cutoff && !#[trigger] occupied.contains(id),
{
    subset_count(occupied_prefix(occupied, cutoff), occupied);
    if forall|id: nat| id < cutoff ==> #[trigger] occupied.contains(id) {
        let prefix = Set::<nat>::range(0, cutoff);
        assert(prefix.subset_of(occupied));
        subset_count(prefix, occupied);
        assert(prefix.len() == cutoff);
    }
}

pub(in crate::pool::banked_lifo) open spec fn authenticated(
    ids: &FreeIds, sample: bitmap_inventory::samples,
) -> bool {
    &&& sample.instance_id() == ids.inventory_id()
    &&& sample.key() == sample.value().revision
    &&& sample.value().valid()
}

/// Gets the physical first sample underlying a completed, unchanged revision.
pub(in crate::pool::banked_lifo) proof fn stable_sample(
    ids: &FreeIds, bound: usize, tracked checks: &Map<nat, WordObservation>, sweep: SweepResult,
) -> (tracked sample: bitmap_inventory::samples)
    requires
        ids.wf(), 0 < bound <= ids.capacity(),
        ids.missed(bound, ceil_words(bound as nat), *checks), ids.completed(bound, *checks, sweep),
        sweep.later.is_none(),
    ensures authenticated(ids, sample), Revision::of(sample) == sweep.first,
{
    assert(ceil_words(bound as nat) > 0);
    ids.missed_word(bound, ceil_words(bound as nat), *checks, 0);
    let tracked first = checks.tracked_borrow(0);
    first.snapshot.clone()
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn quota_layout_facts(&self, capacity: u32) -> bool {
        let size = capacity as nat;
        &&& self.encoding.wf() && self.encoding.capacity() == capacity
        &&& self.records@.len() == 2 * size
        &&& self.epochs@.len() == 3 * size
        &&& self.free_records.wf() && self.free_records.capacity() == self.records@.len()
        &&& self.free_epochs.wf() && self.free_epochs.capacity() == self.epochs@.len()
    }

    pub(in crate::pool) closed spec fn quota_layout(&self, capacity: u32) -> bool {
        self.quota_layout_facts(capacity)
    }

    pub(in crate::pool::banked_lifo) proof fn project_quota_layout(&self, capacity: u32)
        ensures self.quota_layout(capacity) == self.quota_layout_facts(capacity),
    {
    }

    /// A full bounded scan following this census either began at a later
    /// revision or crossed a bitmap change. Push excludes its own reserved
    /// actor as well as the open head's roster. Removal excludes the roster.
    pub(in crate::pool::banked_lifo) proof fn record_miss_advanced(
        &self, tracked census: &CohortCensus, source: CensusSource<'_>,
        head: (InstanceId, nat, InstanceId), root: CohortRoots::messages,
        available: u32, requester: Option<nat>, structural: Option<OccupationId>,
        active: Map<nat, (OccupationId, Option<OccupationId>)>, closing: Map<nat, (Option<OccupationId>, OccupationId)>,
        sweep: SweepResult,
    )
        requires
            self.quota_layout(self.capacity()), 0 < available <= self.capacity(),
            source.records == &self.free_records,
            census.at(source, head, self.capacity(), census.available().len() as u32, root),
            census.installed_roles(self.capacity(), structural, active, closing),
            available == census.available().len() + (if requester.is_some() { 1int } else { 0int }),
            requester.is_some() ==> {
                let actor = requester.unwrap();
                &&& actor < self.capacity() && !census.parked().dom().contains(actor)
                &&& !closing.dom().contains(actor) && census.charge((actor, 0nat)).is_none()
                &&& census.charge((actor, 1nat)).is_some() ==> census.charge((actor, 1nat)) == structural
            },
            FreeIds::follows_floor(census.records(), sweep.first),
            sweep.witnessed(self.free_records.inventory_id(), self.encoding.physical_bound(available) as nat),
        ensures
            census.records().key() < sweep.first.snapshot.revision
                || sweep.later.is_some() && census.records().key() < sweep.later.unwrap().snapshot.revision,
    {
        if sweep.later.is_none() && census.records().key() == sweep.first.snapshot.revision {
            let positions = record_bills(census, source, head, self.capacity(), root, requester, structural, active, closing);
            let excluded = if requester.is_some() { census.available().insert(requester.unwrap()) } else { census.available() };
            let spare = if structural.is_some() { Some(structural.unwrap().index) } else { None };
            let tracked sample = census.record_snapshot();
            let actors = Set::<nat>::range(0, self.capacity() as nat);
            if requester.is_some() {
                assert(!census.available().contains(requester.unwrap()));
                assert(actors.contains(requester.unwrap()));
            }
            assert(excluded.len() == available);
            let accounts = account_live_positions(sample, spare, positions);
            self.project_quota_layout(self.capacity());
            self.record_prefix_has_room(available, sample, excluded, spare, accounts);
            let bound = self.encoding.physical_bound(available) as nat;
            let vacant = choose|id: nat| id < bound && !#[trigger] sample.value().occupied.contains(id);
            assert(sweep.first.snapshot.occupied.contains(vacant));
        }
    }

    /// A stable bounded miss contradicts the quota at the same bitmap revision
    /// when the head's checked positions cover the live occupations.
    pub(in crate::pool::banked_lifo) proof fn no_stable_record_miss(
        &self, available: u32, tracked census: &CohortCensus,
        source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), root: CohortRoots::messages,
        excluded: Set<nat>, structural: Option<nat>, positions: Map<(nat, nat), OccupationId>,
        tracked checks: &Map<nat, WordObservation>, sweep: SweepResult,
    )
        requires
            self.quota_layout(self.capacity()), 0 < available <= self.capacity(),
            source.records == &self.free_records,
            census.at(source, head, self.capacity(), census.available().len() as u32, root),
            census.available().subset_of(excluded) && excluded.len() == available,
            excluded.subset_of(Set::<nat>::range(0, self.capacity() as nat)),
            positions.dom().subset_of(record_positions(
                Set::<nat>::range(0, self.capacity() as nat).difference(excluded))),
            covers_occupations(Revision::of(census.records()), structural, positions),
            Revision::of(census.records()) == sweep.first && sweep.later.is_none(),
            {
                let bound = self.encoding.physical_bound(available) as usize;
                &&& self.free_records.missed(bound, ceil_words(bound as nat), *checks)
                &&& self.free_records.completed(bound, *checks, sweep)
                &&& sweep.witnessed(self.free_records.inventory_id(), bound as nat)
            },
        ensures false,
    {
        self.project_quota_layout(self.capacity());
        let bound = self.encoding.physical_bound(available) as usize;
        let tracked sample = stable_sample(&self.free_records, bound, checks, sweep);
        let accounts = account_live_positions(&sample, structural, positions);
        self.record_prefix_has_room(available, &sample, excluded, structural, accounts);
        let vacant = choose|id: nat| id < bound && !#[trigger] sample.value().occupied.contains(id);
        assert(sweep.first.snapshot.occupied.contains(vacant));
    }

    /// Counts the records for a positive availability row at the sampled revision.
    pub(in crate::pool::banked_lifo) proof fn record_prefix_has_room(
        &self, available: u32, tracked sample: &bitmap_inventory::samples,
        excluded: Set<nat>, structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
    )
        requires
            self.quota_layout(self.encoding.capacity()), 0 < available <= self.encoding.capacity(),
            authenticated(&self.free_records, *sample),
            excluded.subset_of(Set::<nat>::range(0, self.encoding.capacity() as nat)),
            excluded.len() == available,
            record_accounts(sample.value().occupied, structural, accounts),
            accounts.values().subset_of(record_positions(
                Set::<nat>::range(0, self.encoding.capacity() as nat).difference(excluded))),
        ensures
            sample.value().occupied.len() <= 2 * (self.encoding.capacity() - available) + 1,
            occupied_prefix(sample.value().occupied, self.encoding.physical_bound(available) as nat).len()
                < self.encoding.physical_bound(available),
            exists|id: nat| id < self.encoding.physical_bound(available)
                && !#[trigger] sample.value().occupied.contains(id),
    {
        let size = self.encoding.capacity() as nat;
        let slots = Set::<nat>::range(0, size);
        let actors = slots.difference(excluded);
        count_remaining(slots, excluded);
        count_record_positions(actors);
        count_records(sample.value().occupied, structural, accounts, record_positions(actors));
        prefix_has_room(sample.value().occupied, self.encoding.physical_bound(available) as nat);
    }

    /// Counts the records for the zero row with the requester's position still unused.
    pub(in crate::pool::banked_lifo) proof fn record_zero_row_has_room(
        &self, tracked sample: &bitmap_inventory::samples, requester: (nat, nat),
        structural: Option<nat>, accounts: Map<nat, (nat, nat)>,
    )
        requires
            self.quota_layout(self.encoding.capacity()),
            authenticated(&self.free_records, *sample),
            requester.0 < self.encoding.capacity() && requester.1 < 2,
            record_accounts(sample.value().occupied, structural, accounts),
            accounts.values().subset_of(record_positions(Set::<nat>::range(0, self.encoding.capacity() as nat))),
            !accounts.values().contains(requester),
            structural.is_some() ==> !accounts.values().contains((requester.0, (1 - requester.1) as nat)),
        ensures
            sample.value().occupied.len() < 2 * self.encoding.capacity(),
            occupied_prefix(sample.value().occupied, self.encoding.physical_bound(0) as nat).len()
                < self.encoding.physical_bound(0),
            exists|id: nat| id < self.encoding.physical_bound(0)
                && !#[trigger] sample.value().occupied.contains(id),
    {
        let slots = Set::<nat>::range(0, self.encoding.capacity() as nat);
        let positions = record_positions(slots);
        count_record_positions(slots);
        assert(slots.contains(requester.0));
        record_position_present(slots, requester);
        let available_positions = positions.remove(requester);
        if structural.is_some() {
            let other = (requester.0, (1 - requester.1) as nat);
            record_position_present(slots, other);
            assert(available_positions.contains(other));
            count_records(sample.value().occupied, structural, accounts, available_positions.remove(other));
        } else {
            count_records(sample.value().occupied, structural, accounts, available_positions);
        }
        prefix_has_room(sample.value().occupied, self.encoding.physical_bound(0) as nat);
    }

    /// Counts epochs while the requester still holds its direct charge.
    pub(in crate::pool::banked_lifo) proof fn epoch_prefix_has_room(
        &self, tracked sample: &bitmap_inventory::samples, requester: nat,
        tracked direct: &epoch_charges::slots, charges: Map<nat, nat>,
    )
        requires
            self.quota_layout(self.encoding.capacity()),
            authenticated(&self.free_epochs, *sample),
            requester < self.encoding.capacity(),
            direct.instance_id() == self.backing_budget(),
            direct.element() == 2 * self.encoding.capacity() + requester,
            charges.dom() == sample.value().occupied && charges.is_injective(),
            charges.values().subset_of(Set::<nat>::range(0, self.epochs@.len())),
            !charges.values().contains(direct.element() as nat),
        ensures
            sample.value().occupied.len() < self.epochs@.len() == 3 * self.encoding.capacity(),
            charges.values().intersect(Set::<nat>::range(0, (2 * self.encoding.capacity()) as nat)).len()
                <= 2 * self.encoding.capacity(),
            charges.values().intersect(Set::<nat>::range(
                (2 * self.encoding.capacity()) as nat, self.epochs@.len())).len() < self.encoding.capacity(),
            occupied_prefix(sample.value().occupied, self.epochs@.len()).len() < self.epochs@.len(),
            exists|id: nat| id < self.epochs@.len() && !#[trigger] sample.value().occupied.contains(id),
    {
        let size = self.encoding.capacity() as nat;
        let record_positions = Set::<nat>::range(0, (2 * size) as nat);
        let direct_positions = Set::<nat>::range((2 * size) as nat, self.epochs@.len());
        let positions = Set::<nat>::range(0, self.epochs@.len());
        let reserved = direct.element() as nat;
        assert(direct_positions.contains(reserved) && positions.contains(reserved));
        assert(record_positions.len() == 2 * size && direct_positions.len() == size);
        subset_count(charges.values().intersect(record_positions), record_positions);
        subset_count(charges.values().intersect(direct_positions), direct_positions.remove(reserved));
        charges.lemma_injective_values_len();
        subset_count(charges.values(), positions.remove(reserved));
        prefix_has_room(sample.value().occupied, self.epochs@.len());
    }
}

} // verus!
