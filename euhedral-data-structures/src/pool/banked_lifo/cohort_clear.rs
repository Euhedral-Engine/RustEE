// verus: proven
//! Removing an adopted root and releasing its structural reference.

#[cfg(verus_keep_ghost)]
use super::custody::DebtSettlementReceipt;
#[cfg(verus_keep_ghost)]
use super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::epoch::Epoch;
#[cfg(verus_keep_ghost)]
use super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{EpochRegistration, RootEdit, root_epoch};
#[cfg(verus_keep_ghost)]
use super::trusted::backings::RecordSupport;
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::DebtCommitted;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::EpochLifetime;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{EpochAccess, EpochReset};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::DebtAcknowledgment;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{
    ClearedRoot, CohortAction, CohortRecords, RootDependency, has_predecessor, registered_epoch,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::MarkObservation;
#[cfg(verus_keep_ghost)]
use super::trusted::{
    ActorPhase, BankedReady, CohortRoots, SlotActor, create_open_invariant_credit,
};
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, UNINITIALIZED};
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::trusted::cohort_actors::CohortActorEdit;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn clear_input(
        &self, head: &LifoHead, expected: u64, id: usize, ready: &BankedReady, stamp: &MarkObservation,
        observed: &CohortRoots::messages, held: RecordSupport, commit: Option<&DebtCommitted>,
        sponsor: SlotActor, amount: u64, link_ns: int, entered: ThreadView,
    ) -> bool {
        &&& head.uses(self, link_ns) && self.record_allocation_shape()
        &&& self.epoch_storage_started(*ready) && self.free_records.started(ready.record_registration().0)
        &&& self.encoding.valid(0, id) && id != self.encoding.empty_id()
        &&& self.encoding.word(0, id) == expected && expected != UNINITIALIZED
        &&& observed.instance_id() == head.fast.tagged.record_log_id()
        &&& observed.value().describes(self.encoding, self.free_records.start_id(), (0, id))
        &&& observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (0, id))
        &&& observed.value().closure.is_some()
        &&& observed.value().closure_describes(self.encoding, head.fast.tagged.inline_registration(), (0, id))
        &&& entered.contains(observed.value().view)
        &&& entered.contains(observed.value().closure.unwrap().view)
        &&& tag(stamp.element().1.word) == COHORT
        &&& head.fast.tagged.observes(stamp.element().1.word, *stamp, entered)
        &&& self.debt_settlement_input(id, held, amount, commit, entered)
        &&& sponsor.instance_id() == self.slot_actor_id()
        &&& sponsor.clearable(head.fast.tagged.actor_registration().1, id, observed.value().identity, entered)
        &&& commit.is_some() ==> sponsor.value().may_pay(commit.unwrap().key())
        &&& if held.member.is_some() {
            let member = held.member.unwrap().key();
            sponsor.value().enrolled_as(member)
        } else {
            &&& amount == 1 && sponsor.value().can_pin()
            &&& held.raw.is_some() ==> held.raw.unwrap().raw_actor() == Some(sponsor.key())
        }
        &&& self.backing_namespace() != head.fast.tagged.namespace()
        &&& self.debt_namespace() != self.backing_namespace()
        &&& self.debt_namespace() != head.fast.tagged.namespace()
        &&& observed.value().publication.is_some() == held.snapshot().is_some()
        &&& held.snapshot().is_some() ==> {
            let units = held.snapshot().unwrap();
            let published = units.publication.value();
            &&& Some(published) == observed.value().publication
            &&& Some((units.publication.instance_id(), units.birth)) == observed.value().identity
            &&& EpochRegistration::described_by(published)
            &&& registered_epoch(published, self.free_epochs.keys(), head.fast.tagged.inline_registration())
            &&& self.records@[id as int].ref_count().namespace() != head.fast.tagged.namespace()
        }
        &&& {
            let origin = observed.value().closure.unwrap().epoch;
            if origin.identity.birth.is_none() {
                &&& head.initial_epoch.initial_seen(entered)
                &&& head.initial_epoch.namespace() != head.fast.tagged.namespace()
                &&& head.initial_epoch.ref_count().namespace() != head.fast.tagged.namespace()
            } else {
                let index = origin.identity.index();
                &&& index < self.epochs@.len() && id < self.records@.len()
                &&& self.epochs@[index as int].namespace() != head.fast.tagged.namespace()
                &&& self.epochs@[index as int].ref_count().namespace() != head.fast.tagged.namespace()
                &&& self.epochs@[index as int].ref_count().namespace() != self.records@[id as int].ref_count().namespace()
            }
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn clear_retained_input(
        &self, head: &LifoHead, origin: EpochRegistration, held: RecordSupport,
        retained: EpochLifetime, entered: ThreadView,
    ) -> bool {
        let identity = retained.identity();
        &&& retained.seen(entered)
        &&& identity.index() == origin.identity.index()
        &&& self.epoch_at(identity.index(), identity)
        &&& if identity.birth.is_some() {
            held.raw.is_some()
        } else {
            &&& identity.key == head.initial_epoch.key()
            &&& retained.reset() == head.initial_epoch.access_reset(EpochAccess::Permanent)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn clear_output(
        &self, head: &LifoHead, expected: u64, id: usize, observed: &CohortRoots::messages,
        held: RecordSupport, commit: Option<&DebtCommitted>, sponsor: SlotActor, amount: u64,
        entered: ThreadView, finished: ThreadView,
        cleared: (RecordSupport, CohortRoots::adopted, ClearedRoot, Ghost<EpochReset>,
            DebtSettlementReceipt, SlotActor),
    ) -> bool {
        &&& finished.contains(entered)
        &&& id == FIRST_EPOCH ==> cleared.0 == held
        &&& sponsor.after_clear(cleared.5)
        &&& cleared.4.discharged().is_some()
            ==> cleared.4.discharged().unwrap().value().actor() == Some(sponsor)
        &&& cleared.0.snapshot().is_some() == held.snapshot().is_some()
        &&& cleared.0.for_registry(self.backing_id())
        &&& cleared.0.member.is_some() == held.member.is_some()
        &&& cleared.0.member.is_some() ==> cleared.0.member.unwrap().key() == held.member.unwrap().key()
        &&& cleared.0.snapshot().is_some() ==> {
            let units = cleared.0.snapshot().unwrap();
            &&& units.acquired(self.records@[id as int].ref_count(), finished, amount)
            &&& units.publication == held.snapshot().unwrap().publication && units.birth == held.snapshot().unwrap().birth
            &&& held.snapshot().unwrap().ordinary() ==> units.ordinary()
            &&& amount == 1 ==> units.raw_actor() == held.snapshot().unwrap().raw_actor()
        }
        &&& cleared.1.instance_id() == head.fast.tagged.record_log_id()
        &&& cleared.1.key() == observed.value().closure.unwrap().epoch
        &&& cleared.1.value() == observed.value().closure.unwrap().epoch.reset_at + 1
        &&& cleared.2.entered.contains(entered)
        &&& {
            let root = observed.value();
            let subject = if root.publication.is_some() { Some((root.identity.unwrap(), root.publication.unwrap())) }
                else { None };
            &&& cleared.4.for_head(self, id, subject, commit, entered, finished)
            &&& cleared.2.entered.contains(cleared.4.finished())
        }
        &&& cleared.2.witnessed(self, head, expected, id, observed.value(), finished)
        &&& {
            let registration = cleared.1.key();
            let counted = registration.identity.birth.is_some();
            let index = registration.identity.index();
            let epoch = if counted { self.epochs@[index as int] } else { head.initial_epoch };
            let reset = cleared.3@;
            &&& counted ==> index < self.epochs@.len()
            &&& epoch.key() == registration.identity.key
            &&& !counted ==> reset == head.initial_epoch.access_reset(EpochAccess::Permanent)
            &&& observed.value().publication.is_some() ==> reset == observed.value().publication.unwrap().epoch_reset
            &&& reset.birth == registration.identity.birth
            &&& reset.pending == Some(registration.pending)
            &&& reset.domain == Some(registration.domain)
            &&& reset.presence == registration.presence && reset.presence == epoch.presence_id()
            &&& reset.cursor.point.loc() == epoch.cursor_loc()
            &&& reset.cursor.point == registration.cursor_point
            &&& reset.cursor.last == registration.reset_at
            &&& reset.cursor.last + 1 == cleared.1.value()
            &&& reset.cursor.point.get_timestamp(finished).is_some()
            &&& reset.cursor.point.get_timestamp(finished).unwrap() > reset.cursor.last
            &&& forall|selected: &Epoch, access: EpochAccess|
                *selected == epoch && selected.can_access(access, finished)
                    && #[trigger] selected.access_reset(access) == reset
                ==> selected.cursor_published(access, finished)
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(word =>
        requires self.record_allocation_shape(),
        ensures word == self.encoding.word(0, self.encoding.empty_id()),
            word != UNINITIALIZED,
        no_unwind
    )]
    pub(super) fn empty(&self) -> u64 {
        let id = self.records.len();
        proof! { assert(self.encoding.valid(0, id)); }
        self.encoding.pack(0, id)
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(observed): Tracked<&CohortRoots::messages>, Tracked(adopted): Tracked<CohortRoots::adopted>,
            Tracked(dependency): Tracked<Option<RootDependency<'_>>>, Ghost(link_ns): Ghost<int>, Tracked(sponsor): Tracked<SlotActor>, Tracked(winner): Tracked<Option<&DebtAcknowledgment>>
            -> output: Tracked<(ClearedRoot, SlotActor)>
        requires
            sponsor.instance_id() == self.slot_actor_id(),
            id != FIRST_EPOCH && has_predecessor(observed.value().publication.unwrap())
                ==> winner.is_some() && winner.unwrap().matches(observed.value().identity.unwrap()),
            sponsor.clearable(head.fast.tagged.actor_registration().1, id, observed.value().identity, old(vs)@),
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            self.encoding.valid(0, id), id != self.encoding.empty_id(),
            self.encoding.word(0, id) == expected, expected != UNINITIALIZED,
            observed.instance_id() == head.fast.tagged.record_log_id(),
            observed.value().describes(self.encoding, self.free_records.start_id(), (0, id)),
            old(vs)@.contains(observed.value().view),
            observed.value().publication.is_some() == (id != FIRST_EPOCH),
            observed.value().publication.is_some() ==> {
                let published = observed.value().publication.unwrap();
                &&& self.record_at(id)
                &&& self.records@[id as int].key() == published.binding.key
                &&& EpochRegistration::described_by(published)
                &&& registered_epoch(published, self.free_epochs.keys(), head.fast.tagged.inline_registration())
            },
            adopted.instance_id() == head.fast.tagged.record_log_id(),
            adopted.key() == root_epoch(head.fast.tagged.inline_registration(), observed.value().publication),
            adopted.key().cursor_visible(old(vs)@),
            self.backing_namespace() != head.fast.tagged.namespace(),
            self.debt_namespace() != self.backing_namespace(),
            self.debt_namespace() != head.fast.tagged.namespace(),
            dependency.is_some() == (id != FIRST_EPOCH),
            dependency.is_some() ==> {
                let held = dependency.unwrap();
                &&& held.count == self.records@[id as int].ref_count()
                &&& held.for_backing(self.backing_id())
                &&& held.acquired(self.free_records.start_id(), id, old(vs)@)
                &&& held.count.namespace() != self.backing_namespace()
                &&& held.count.namespace() != head.fast.tagged.namespace()
                &&& observed.value().publication == Some(held.snapshot().unwrap().publication.value())
                &&& observed.value().identity == Some((held.snapshot().unwrap().publication.instance_id(), held.snapshot().unwrap().birth))
            },
        ensures sponsor.after_clear(output@.1), output@.0.entered == old(vs)@, output@.0.witnessed(self, head, expected, id, observed.value(), final(vs)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the root and release receipts to the unit return"
    )]
    pub(super) fn clear_published_root(&self, head: &LifoHead, expected: u64, id: usize) {
        let next = self.empty();
        proof_decl! {
            head.project_cohort(self, link_ns);
            self.epoch_allocation_range(*ready);
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked backing = self.allocator_backing();
            let tracked debts = self.allocator_debts();
            let ghost empty = self.encoding.empty_id();
            let tracked edit = RootEdit {
                owner: None, fresh: None, ticket: None, observed: Some(observed.clone()),
                link: None, adopted: Some(adopted), read_view: vs@,
            };
            if id != FIRST_EPOCH {
                self.project_record_at(id);
            }
            let ghost tagged = &head.fast.tagged;
            let ghost previous = (0u32, id);
            let ghost following = (0u32, empty);
            assert(self.encoding.valid(following.0, following.1));
            assert(CohortRecords::proposed_root(self.encoding, previous, following, tagged.record_registry(),
                CohortAction::Clear, None, vs@, self.backing_id()));
            assert(edit.offered(CohortAction::Clear, tagged.inline_registration(), previous, self.encoding,
                tagged.record_log_id(), tagged.record_registry(), None, vs@));
            let ghost entered = vs@;
            let tracked receipt;
        }
        let exchanged = {
            proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(dependency), Tracked(None), Ghost((0u32, id)),
            Ghost((0u32, empty)), Ghost(CohortAction::Clear), Tracked(edit), Tracked(backing),
            Tracked(debts), Tracked(None), Tracked(None), Tracked(CohortActorEdit::unchanged()), Tracked(None), Tracked(Some(sponsor)), Tracked(winner) => Tracked(receipt) }
            head.fast.tagged.compare_cohort(expected, next)
        };
        proof_decl! {
            let ghost compared = vs@;
            let ghost mut released = None;
            let tracked mut vacancy_sample = None;
            let tracked mut restored = None;
            let tracked hold = receipt.10.tracked_unwrap();
            let tracked retiring = if exchanged.is_ok() { Some((hold, Ghost(1nat))) } else {
                restored = Some(hold.into_idle(self.backing_id(), 1));
                None
            };
        }
        if exchanged.is_ok() {
            proof_decl! {
                let tracked units = receipt.2;
                if units.is_some() {
                    let epoch = units.unwrap().publication.value().epoch;
                    if epoch.birth.is_some() {
                        self.confirm_counted_epoch_at(*ready, epoch);
                    } else {
                        self.permanent_epoch_at(epoch);
                    }
                }
                let tracked returned;
            }
            proof_with! { Tracked(vs), Tracked(units), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None), Tracked(None), Tracked(None), Tracked(retiring)
            => Tracked(returned) }
            self.release_record(id, 1);
            proof! {
                restored = returned.8;
                if returned.0@.0.is_some() {
                    released = Some((returned.0@.0.unwrap(), returned.0@.1));
                    vacancy_sample = returned.2;
                }
            }
        }
        proof_decl! { let tracked output = (ClearedRoot { cas: receipt.0, vacancy_sample, entered, compared, released }, restored.tracked_unwrap()); }
        proof_with! { |= Tracked(output) }
        ()
    }
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(stamp): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(held): Tracked<RecordSupport>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Ghost(amount): Ghost<u64>, Ghost(link_ns): Ghost<int>,
            Tracked(sponsor): Tracked<SlotActor>, Tracked(retained): Tracked<Option<&EpochLifetime>>
            -> cleared: Tracked<(RecordSupport, CohortRoots::adopted, ClearedRoot, Ghost<EpochReset>,
                DebtSettlementReceipt, SlotActor)>
        requires
            self.clear_input(head, expected, id, ready, stamp, observed, held, commit, sponsor, amount, link_ns, old(vs)@),
            retained.is_some() ==> self.clear_retained_input(head, observed.value().closure.unwrap().epoch,
                held, *retained.unwrap(), old(vs)@),
        ensures
            self.clear_output(head, expected, id, observed, held, commit, sponsor, amount, old(vs)@, final(vs)@, cleared@),
            retained.is_some() ==> {
                &&& retained.unwrap().identity() == cleared@.1.key().identity
                &&& retained.unwrap().reset() == cleared@.3@
            },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the detached root and remaining live record support"
    )]
    pub(super) fn clear(&self, head: &LifoHead, expected: u64, id: usize) {
        proof_decl! {
            head.project_cohort(self, link_ns);
            self.epoch_allocation_range(*ready);
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked backing = self.allocator_backing();
            let ghost invoked = vs@;
            let ghost origin = observed.value().closure.unwrap().epoch;
            head.project_inline_backing(self, link_ns);
            assert(origin == root_epoch(head.fast.tagged.inline_registration(), observed.value().publication));
            let tracked settled;
        }
        proof_with! { Tracked(&mut *vs), Tracked(held), Ghost(amount), Tracked(commit),
        Tracked(records), Tracked(epochs), Tracked(sponsor) => Tracked(settled) }
        self.settle_debt(id);
        proof_decl! {
            let tracked (support, settlement, returned_actor) = settled;
            let ghost settled_view = vs@;
            let tracked live = if id != FIRST_EPOCH { Some(&support) } else { None };
            let tracked epoch_read;
        }
        let epoch_id = {
            proof_with! { Tracked(&mut *vs), Tracked(live), Ghost(amount) => Tracked(epoch_read) }
            self.record_epoch(id)
        };
        proof_decl! {
            if support.snapshot().is_some() {
                let actual = support.snapshot().unwrap().publication;
                assert(actual == held.snapshot().unwrap().publication);
                assert(Some(actual.value()) == observed.value().publication);
                assert(origin.identity == actual.value().epoch);
            } else {
                assert(origin == head.fast.tagged.inline_registration());
            }
            assert(epoch_id == origin.identity.index());
            if epoch_id != FIRST_EPOCH {
                self.confirm_counted_epoch_at(*ready, origin.identity);
                self.project_counted_epoch(epoch_id, origin.identity);
            }
            if id != FIRST_EPOCH {
                self.project_record_at(id);
                let cell = self.records@[id as int];
                let units = support.snapshot().unwrap();
                units.forward(cell.ref_count(), settled_view, vs@, amount);
                assert(self.backing_namespace() != cell.namespace());
                assert(self.backing_namespace() != cell.ref_count().namespace());
                assert(support.for_registry(self.backing_id()) && support.snapshot().is_some());
                assert(units.acquired(cell.ref_count(), vs@, amount));
                assert(Some(units.publication.value()) == observed.value().publication);
                assert(Some((units.publication.instance_id(), units.birth)) == observed.value().identity);
            }
            stamp.element().1.preserve_links(invoked, vs@);
            assert(head.fast.tagged.observes(stamp.element().1.word, *stamp, vs@));
            let ghost slot_started = vs@;
            let ghost slot_read;
        }
        let epoch = self.epoch(head, epoch_id);
        let top = {
            proof_with! { Tracked(&mut *vs), Tracked(stamp), Tracked(observed), Tracked(&support),
            Ghost(0u32), Ghost(amount), Ghost(link_ns) => Ghost(slot_read) }
            self.record_slot(head, id)
        };
        proof_decl! {
            let tracked _fields = epoch.fields_invariant();
            assert(epoch.ref_count().key().3 == self.backing_id());
            let tracked access = if epoch_id == FIRST_EPOCH {
                epoch.forward_initial(invoked, vs@);
                EpochAccess::Permanent
            } else {
                let tracked count = *epoch_read.1.tracked_borrow();
                support.snapshot().unwrap().forward(count, slot_started, vs@, amount);
                EpochAccess::Record(count, &support, backing, amount)
            };
            epoch.project_record_access(access, vs@);
            let ghost reset = epoch.access_reset(access);
            if epoch_id == FIRST_EPOCH {
                let publication = epoch.inline_publication(vs@);
                assert(publication.reset.pending.is_some() && publication.reset.domain.is_some());
                assert(origin == head.fast.tagged.inline_registration());
                assert(origin.inline_reset == Some(reset));
                if observed.value().publication.is_some() {
                    let published = observed.value().publication.unwrap();
                    assert(published.epoch.birth.is_none());
                    assert(EpochRegistration::from_record(published) == origin);
                    assert(published.epoch_reset == reset);
                }
            } else {
                let publication = support.snapshot().unwrap().publication.value();
                assert(EpochRegistration::described_by(publication));
                assert(origin == EpochRegistration::from_record(publication));
            }
            let tracked record_credit = create_open_invariant_credit();
            let tracked epoch_credit = create_open_invariant_credit();
            if retained.is_some() {
                let tracked lifetime = retained.tracked_unwrap();
                self.project_epoch_identity(epoch_id, lifetime.identity());
                lifetime.forward(invoked, vs@);
                if epoch_id != FIRST_EPOCH {
                    self.project_counted_epoch(epoch_id, lifetime.identity());
                    let tracked count = *epoch_read.1.tracked_borrow();
                    let tracked units = support.raw.tracked_borrow();
                    assert(units.publication.value().epoch == origin.identity);
                    assert(lifetime.identity().key == epoch.key());
                    epoch.agree_retained_record_epoch(count, units, lifetime, vs@, amount, record_credit, epoch_credit);
                } else {
                    assert(lifetime.identity().birth.is_none() && origin.identity.birth.is_none());
                    assert(lifetime.identity().key == head.initial_epoch.key() && origin.identity.key == head.initial_epoch.key());
                }
                assert(lifetime.identity() == origin.identity);
                assert(lifetime.reset() == reset);
            }
            let ghost closure = observed.value().closure.unwrap();
            assert(top == closure.tip.0);
            assert(origin.identity == epoch.access_identity(access));
            assert(origin.presence == if epoch.permanent() { epoch.presence_id() } else { reset.presence });
            assert(origin.reset_at == reset.cursor.last);
            assert(Some(origin.pending) == reset.pending);
            assert(Some(origin.domain) == reset.domain);
            assert(vs@.contains(closure.view));
            let tracked adopted;
        }
        let _ = {
            proof_with! { Tracked(&mut *vs), Tracked(&access), Tracked(observed) => Tracked(adopted) }
            head.fast.tagged.adopt_epoch_cursor(epoch, top)
        };
        proof_decl! {
            let tracked dependency = if id == FIRST_EPOCH {
                None
            } else {
                let tracked count = *epoch_read.1.tracked_borrow();
                support.snapshot().unwrap().forward(count, settled_view, vs@, amount);
                Some(if support.raw.is_some() {
                    RootDependency::raw(count, support.raw.tracked_borrow(), amount)
                } else {
                    RootDependency::member(count, support.member.tracked_borrow(), amount)
                })
            };
            assert(origin.cursor_point == reset.cursor.point);
            assert(origin.cursor_visible(vs@));
            let ghost after_adoption = vs@;
            let tracked keep = adopted.0.clone();
            let tracked root;
            let tracked winner = settlement.borrow_acknowledgment();
        }
        proof_with! { Tracked(&mut *vs), Tracked(ready), Tracked(observed), Tracked(adopted.0),
        Tracked(dependency), Ghost(link_ns), Tracked(returned_actor), Tracked(winner) => Tracked(root) }
        self.clear_published_root(head, expected, id);
        proof_decl! {
            if support.snapshot().is_some() {
                let units = support.snapshot().unwrap();
                units.forward(self.records@[id as int].ref_count(), settled_view, vs@, amount);
            }
            epoch.keep_cursor_publication(access, after_adoption, vs@);
            assert(epoch.key() == keep.key().identity.key);
            assert(reset.birth == keep.key().identity.birth);
            assert(reset.pending == Some(keep.key().pending));
            assert(reset.domain == Some(keep.key().domain));
            assert(reset.presence == keep.key().presence && reset.presence == epoch.presence_id());
            assert(reset.cursor.point.loc() == epoch.cursor_loc());
            assert(reset.cursor.last + 1 == keep.value());
            assert(reset.cursor.point.get_timestamp(vs@).is_some());
            assert(reset.cursor.point.get_timestamp(vs@).unwrap() > reset.cursor.last);
            assert forall|selected: &Epoch, reader: EpochAccess|
                *selected == *epoch && selected.can_access(reader, vs@)
                    && #[trigger] selected.access_reset(reader) == reset
                implies selected.cursor_published(reader, vs@) by {
            }

            let tracked cleared = (support, keep, root.0, Ghost(reset), settlement, root.1);
        }
        proof_with! { |= Tracked(cleared) }
        ()
    }
}
