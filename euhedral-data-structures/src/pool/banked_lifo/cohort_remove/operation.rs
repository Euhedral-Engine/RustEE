// verus: proven
//! Conditional removal from an open cohort.

#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::free_ids::{CandidateLoan, FreeIds, ceil_words};
#[cfg(verus_keep_ghost)]
use super::super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::{EpochRegistration, RootEdit, root_epoch};
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{
    BackingPred, ChargeRole, MemberId, MemberKey, MemberMode, RecordSupport, SettledRow, UnitRow,
    same_record_units,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::owns_write;
#[cfg(verus_keep_ghost)]
use super::super::trusted::debt_calls::DebtCommitted;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::{EpochLifetime, RetainOrigin};
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::pending::BackedPop;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::{
    RecordPublication, ReferenceUnits, carries_raw, carries_raw_single,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::{
    CohortAction, CohortRecords, CohortRemoval, RootDependency, belongs_to, registered_epoch,
    registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::MarkObservation;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, CohortRoots, SlotActor};
#[cfg(verus_keep_ghost)]
use super::super::word::{COHORT, UNINITIALIZED};
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::{AcqRel, Acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{update_fail, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::trusted::cohort_actors::CohortActorEdit;

verus! {

broadcast use group_thread_view_axioms;

impl BankedLifo {
    /// The epoch of the observed root, held by the inline epoch or by the removal's own record unit.
    proof fn removal_origin<'a>(
        &self, head: &LifoHead, epoch: usize, link_ns: int, publication: Option<RecordPublication>,
        tracked inline: Option<&'a EpochLifetime>, tracked counter: Option<&'a ReferenceCount>,
        tracked support: &'a RecordSupport, view: ThreadView,
    ) -> (tracked origin: RetainOrigin<'a>)
        requires
            head.uses(self, link_ns),
            self.epoch_at(epoch, root_epoch(head.fast.tagged.inline_registration(), publication).identity),
            publication.is_some() ==> {
                &&& EpochRegistration::described_by(publication.unwrap())
                &&& registered_epoch(publication.unwrap(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
            },
            inline.is_some() == (epoch == FIRST_EPOCH),
            inline.is_some() ==> {
                &&& head.initial_epoch.initial_seen(view) && inline.unwrap().seen(view)
                &&& inline.unwrap().identity().birth.is_none()
                &&& inline.unwrap().identity().key == head.initial_epoch.key()
                &&& inline.unwrap().reset() == head.initial_epoch.access_reset(EpochAccess::Permanent)
            },
            inline.is_none() ==> {
                &&& counter.is_some() && publication.is_some() && support.snapshot().is_some()
                &&& publication == Some(support.snapshot().unwrap().publication.value())
                &&& counter.unwrap().wf() && counter.unwrap().backing_id() == self.backing_id()
                &&& support.for_registry(self.backing_id())
                &&& support.snapshot().unwrap().acquired(counter.unwrap(), view, 1)
            },
        ensures
            origin == if inline.is_some() { RetainOrigin::Lifetime(inline.unwrap()) }
                else { RetainOrigin::Record(counter.unwrap(), support, 1) },
            origin.seen(self.backing_id(), view),
            ({
                let selected = root_epoch(head.fast.tagged.inline_registration(), publication);
                &&& origin.identity() == selected.identity
                &&& origin.reset().pending == Some(selected.pending) && origin.reset().domain == Some(selected.domain)
                &&& origin.reset().birth == selected.identity.birth && origin.reset().presence == selected.presence
                &&& origin.reset().cursor.last == selected.reset_at
            }),
    {
        head.project_cohort(self, link_ns);
        head.project_inline_backing(self, link_ns);
        self.project_epoch_identity(epoch, root_epoch(head.fast.tagged.inline_registration(), publication).identity);
        if inline.is_some() {
            let permanent = head.initial_epoch.inline_publication(view);
            assert(permanent.reset == head.fast.tagged.inline_registration().inline_reset.unwrap());
            RetainOrigin::Lifetime(inline.tracked_unwrap())
        } else {
            RetainOrigin::Record(counter.tracked_unwrap(), support, 1)
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(slot =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(member): Tracked<BackedPop>, Tracked(raw): Tracked<Option<ReferenceUnits>>,
            Tracked(counter): Tracked<Option<&ReferenceCount>>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Ghost(actor): Ghost<Option<nat>>, Tracked(sponsor): Tracked<SlotActor>, Ghost(link_ns): Ghost<int>
            -> receipt: Tracked<CohortRemoval>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            available > 0 && self.encoding.valid(available, id),
            expected == self.encoding.word(available, id), expected != UNINITIALIZED,
            observed.instance_id() == head.fast.tagged.record_log_id(),
            observed.value().describes(self.encoding, self.free_records.start_id(), (available, id)),
            observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, id)),
            old(view)@.contains(observed.value().view),
            tag(mark.element().1.word) == COHORT,
            head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.record_operations_ready(self, *ready),
            counter.is_some() == (id != FIRST_EPOCH),
            sponsor.instance_id() == self.slot_actor_id(),
            !member.1.value().departing(),
            if raw.is_some() { sponsor.value() == ActorPhase::Direct(member.1.key()) }
                else if id == FIRST_EPOCH { sponsor.value().holds_member(member.1.key()) }
                else { sponsor.value() == ActorPhase::for_member(member.1.key()) },
            actor.is_some() ==> actor.unwrap() == sponsor.key(),
            raw.is_some() == actor.is_some(), raw.is_some() ==> counter.is_some(),
            id == FIRST_EPOCH ==> epoch == FIRST_EPOCH,
            {
                let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
                &&& self.epoch_at(epoch, selected.identity)
                &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
                &&& member.0.domain() == selected.domain
                &&& member.1.instance_id() == self.backing_id()
                &&& member.1.key() == (MemberKey {
                    epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
                })
                &&& if epoch == FIRST_EPOCH {
                    head.initial_epoch.initial_seen(old(view)@)
                } else {
                    &&& epoch < self.epochs@.len()
                    &&& counter.is_some()
                    &&& counter.unwrap().namespace() != self.epochs@[epoch as int].ref_count().namespace()
                }
            },
            {
                let held = RecordSupport { raw, member: if raw.is_some() { None } else { Some(member.1) } };
                &&& self.debt_settlement_input(id, held, 1, commit, old(view)@)
                &&& raw.is_some() ==> {
                    &&& member.1.value() is Direct
                    &&& carries_raw(raw.unwrap().token.multiset(), actor)
                }
                &&& raw.is_none() && counter.is_some() ==> held.snapshot().unwrap().ordinary()
                &&& counter.is_some() ==> {
                    let publication = held.snapshot().unwrap();
                    &&& self.record_at(id) && id < self.records@.len()
                    &&& counter.unwrap() == self.records@[id as int].ref_count()
                    &&& counter.unwrap().namespace() != head.fast.tagged.namespace()
                    &&& Some(publication.publication.value()) == observed.value().publication
                    &&& Some((publication.publication.instance_id(), publication.birth)) == observed.value().identity
                    &&& publication.publication.value().binding.matches(&self.free_records, id)
                    &&& EpochRegistration::described_by(publication.publication.value())
                    &&& registered_epoch(publication.publication.value(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                }
            },
        ensures
            {
                let root = observed.value();
                let subject = if root.publication.is_some() { Some((root.identity.unwrap(), root.publication.unwrap())) }
                    else { None };
                &&& receipt@.settlement.for_head(self, id, subject, commit, old(view)@, final(view)@)
                &&& receipt@.allocation_views.0.contains(receipt@.settlement.finished())
                &&& receipt@.settlement.discharged().is_some()
                    ==> receipt@.settlement.discharged().unwrap().value().actor() == Some(sponsor)
            },
            final(view)@.contains(old(view)@),
            receipt@.actor == Some(sponsor),
            receipt@.transferred_candidate.is_some() == receipt@.retainer.is_some(),
            receipt@.retainer.is_some() ==> {
                let retainer = receipt@.retainer.unwrap();
                let decrement = receipt@.release.unwrap().0;
                let catalog = (self.slot_actor_id(), self.capacity());
                &&& retainer.witnessed(decrement, catalog, (available + 1) as u64)
                &&& retainer.present_after(decrement, catalog, (available + 1) as u64)
            },
            receipt@.retired_candidate.is_some() == (slot.is_none() && receipt@.comparison.is_some()
                && receipt@.release.is_some() && receipt@.release.unwrap().1.is_some()),
            receipt@.retired_candidate.is_some() ==> {
                let (returned, entered) = receipt@.release.unwrap().1.unwrap();
                let candidate = receipt@.proposed.unwrap().1.binding.occupation;
                &&& returned.occupation == candidate
                &&& self.free_records.released_at_revision(candidate.index as usize, returned,
                    receipt@.retired_candidate.unwrap(), entered, final(view)@)
            },
            receipt@.transferred_candidate.is_some() == (slot.is_none() && receipt@.comparison.is_some()
                && receipt@.release.is_some() && receipt@.release.unwrap().1.is_none()),
            receipt@.transferred_candidate.is_some() ==> {
                let handoff = receipt@.transferred_candidate.unwrap();
                &&& receipt@.proposed.is_some()
                &&& super::super::trusted::rejected_records::covers_handoff(handoff, self.backing_id(),
                    receipt@.release.unwrap().0, receipt@.retainer.unwrap())
                &&& handoff.value().binding.occupation == receipt@.proposed.unwrap().1.binding.occupation
            },
            slot.is_some() == receipt@.owner.is_some(), slot.is_none() == receipt@.retry.is_some(),
            slot.is_some() ==> slot.unwrap() == observed.value().tip.0,
            slot.is_some() ==> {
                let link = receipt@.owner.unwrap();
                &&& link.publication() == observed.value().tip.1.unwrap()
                &&& owns_write(self.link_directory(), slot.unwrap() as nat, link, final(view)@)
            },
            slot.is_some() ==> receipt@.comparison.is_some(),
            receipt@.comparison.is_some() == receipt@.compared.is_some(),
            receipt@.comparison.is_some() == receipt@.proposed.is_some(),
            receipt@.comparison.is_some() == receipt@.allocation.claim.is_some(),
            receipt@.comparison.is_none() == receipt@.missed_words.is_some(),
            receipt@.missed_words.is_some() ==> receipt@.missed_words.unwrap() == receipt@.allocation.inspected,
            receipt@.comparison.is_none() ==> {
                let scan = receipt@.allocation;
                let bound = self.encoding.physical_bound(available) as usize;
                &&& receipt@.allocation_views.0.contains(old(view)@)
                &&& final(view)@ == receipt@.allocation_views.1
                &&& scan.sweep.is_some()
                &&& self.free_records.missed(bound, ceil_words(bound as nat), scan.inspected)
                &&& scan.inspected.dom() == Set::<nat>::range(0, ceil_words(bound as nat))
                &&& self.free_records.completed(bound, scan.inspected, scan.sweep.unwrap())
                &&& FreeIds::scanned_in(scan.inspected, receipt@.allocation_views.0, receipt@.allocation_views.1)
                &&& scan.sweep.unwrap().witnessed(self.free_records.inventory_id(), bound as nat)
                &&& receipt@.settlement.returned().is_some() ==> {
                    let returned = receipt@.settlement.returned().unwrap();
                    let occupation = receipt@.settlement.trace().returned.unwrap().0.occupation;
                    &&& FreeIds::follows_floor(returned, scan.sweep.unwrap().first)
                    &&& !scan.sweep.unwrap().first.has_occupation(occupation)
                }
            },
            receipt@.comparison.is_some() ==> {
                let cas = receipt@.comparison.unwrap();
                let (entered, finished) = receipt@.compared.unwrap();
                let claim = receipt@.allocation.claim.unwrap();
                let candidate = claim.key.index;
                let proposed = receipt@.proposed.unwrap();
                let bound = self.encoding.physical_bound(available) as usize;
                let (sampled, allocated) = receipt@.allocation_views;
                let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
                let new = self.encoding.word(available, candidate);
                &&& receipt@.allocation.sweep.is_none()
                &&& self.witnessed_record_claim(candidate, bound, claim, sampled, allocated)
                &&& candidate != id && self.encoding.valid(available, candidate) && self.encoding.record_id(candidate)
                &&& proposed.1.binding.key == claim.key
                &&& proposed.1.binding.matches(&self.free_records, candidate)
                &&& proposed.1.binding.occupation == claim.bit.occupation_id()
                &&& proposed.0.0 == claim.key.refs.1
                &&& proposed.0.0 == self.records@[candidate as int].ref_count().id()
                &&& proposed.1.epoch == selected.identity
                &&& self.epoch_at(proposed.1.epoch.index(), proposed.1.epoch)
                &&& EpochRegistration::described_by(proposed.1)
                &&& EpochRegistration::from_record(proposed.1) == selected
                &&& registered_epoch(proposed.1, self.free_epochs.keys(), head.fast.tagged.inline_registration())
                &&& proposed.1.view == entered
                &&& sampled.contains(old(view)@) && allocated.contains(sampled) && entered.contains(allocated)
                &&& entered.contains(old(view)@) && final(view)@.contains(finished)
                &&& cas.before.loc() == head.fast.tagged.cohort_loc() && cas.after.loc() == cas.before.loc()
                &&& cas.event.success_order == AcqRel && cas.event.failure_order == Some(Acquire) && cas.event.weak == Some(false)
                &&& cas.roots.is_some() == slot.is_some()
                &&& if slot.is_some() {
                    let (prior, following) = cas.roots.unwrap();
                    &&& CandidateLoan::installation_witness(
                        claim.bit.occupation_id(), &head.fast.tagged, cas, entered, finished)
                    &&& update_success(cas.before, cas.after, entered, finished, expected, new, AcqRel, cas.event)
                    &&& prior.instance_id() == head.fast.tagged.record_log_id()
                    &&& following.instance_id() == prior.instance_id()
                    &&& prior.value().word == expected && following.value().word == new
                    &&& prior.value().describes(self.encoding, self.free_records.start_id(), (available, id))
                    &&& following.value().describes(self.encoding, self.free_records.start_id(), (available, candidate))
                    &&& prior.value().identity == observed.value().identity
                    &&& prior.value().publication == observed.value().publication
                    &&& prior.value().tip == observed.value().tip
                    &&& following.value().tip.0 == receipt@.owner.unwrap().write.value().successor
                    &&& root_epoch(head.fast.tagged.inline_registration(), following.value().publication) == selected
                    &&& prior.key() == cas.event.load_timestamp && following.key() == prior.key() + 1
                    &&& prior.value().view == cas.event.load_message_view && following.value().view == cas.event.store_message_view
                    &&& cas.before.hist().is_max_timestamp(prior.key()) && cas.after.hist().is_max_timestamp(following.key())
                    &&& following.value().identity == Some(receipt@.proposed.unwrap().0)
                    &&& following.value().publication == Some(receipt@.proposed.unwrap().1)
                } else {
                    let actual = cas.before.hist().value(cas.event.load_timestamp);
                    &&& actual != expected && cas.before == cas.after
                    &&& update_fail(cas.before, cas.after, entered, finished, actual, Acquire, cas.event)
                }
            },
            receipt@.epoch_permit.is_some() == (slot.is_some()
                && member.1.value() matches MemberMode::Direct(Some(_))),
            receipt@.epoch_permit.is_some() ==> {
                let right = receipt@.epoch_permit.unwrap();
                &&& MemberMode::Direct(Some(right.key())) == member.1.value()
                &&& right.instance_id() == self.backing_id() && right.value() == ChargeRole::Idle
            },
            receipt@.release.is_some() == (receipt@.comparison.is_some() && (slot.is_none() || id != FIRST_EPOCH)),
            receipt@.release.is_some() ==> {
                let (decrement, vacancy) = receipt@.release.unwrap();
                let index = if slot.is_some() { id } else { receipt@.allocation.claim.unwrap().key.index };
                let amount = (available as u64 + if slot.is_some() { 2u64 } else { 1u64 }) as u64;
                &&& decrement.subject == if slot.is_some() {
                    (observed.value().identity.unwrap(), observed.value().publication.unwrap())
                } else { receipt@.proposed.unwrap() }
                &&& decrement.witnessed(self.records@[index as int].ref_count(), amount, receipt@.compared.unwrap().1)
                &&& final(view)@.contains(decrement.view)
                &&& vacancy.is_some() == (decrement.before == amount)
                &&& if vacancy.is_some() {
                    let (bit, returned) = vacancy.unwrap();
                    &&& returned.contains(decrement.view)
                    &&& bit.occupation == decrement.subject.1.binding.occupation
                    &&& self.free_records.released(index, bit, returned, final(view)@)
                } else { final(view)@ == decrement.view }
            },
            receipt@.settled.is_some() == slot.is_some(),
            receipt@.settled.is_some() ==> {
                &&& receipt@.settled.unwrap().instance_id() == self.backing_id()
                &&& receipt@.settled.unwrap().element() == member.1.key()
            },
            receipt@.raw_permit.is_some() == (slot.is_some() && actor.is_some()),
            receipt@.raw_permit.is_some() ==> {
                let right = receipt@.raw_permit.unwrap();
                &&& right.instance_id() == self.slot_actor_id() && right.key() == actor.unwrap()
                &&& right.value().is_none()
            },
            receipt@.retry.is_some() ==> {
                let (retry, pinned) = receipt@.retry.unwrap();
                &&& retry.0 == member.0 && retry.1.key() == member.1.key()
                &&& retry.1.instance_id() == member.1.instance_id()
                &&& (raw.is_some() || id == FIRST_EPOCH) ==> retry.1 == member.1
                &&& pinned.is_some() == raw.is_some()
                &&& raw.is_none() && id != FIRST_EPOCH ==> {
                    let prior = member.1.value().record().unwrap();
                    let retained = retry.1.value().record();
                    &&& retained.is_some()
                    &&& retained.unwrap().acquired(counter.unwrap(), final(view)@, 1)
                    &&& retained.unwrap().birth == prior.birth
                    &&& retained.unwrap().publication == prior.publication
                    &&& retained.unwrap().ordinary()
                }
                &&& pinned.is_some() ==> {
                    &&& pinned.unwrap().acquired(counter.unwrap(), final(view)@, 1)
                    &&& pinned.unwrap().birth == raw.unwrap().birth
                    &&& pinned.unwrap().publication == raw.unwrap().publication
                    &&& carries_raw(pinned.unwrap().token.multiset(), actor)
                }
            },
    )]
    pub(in crate::pool::banked_lifo) fn remove_pinned(
        &self,
        head: &LifoHead,
        expected: u64,
        available: u32,
        id: usize,
        epoch: usize,
    ) -> Option<u32> {
        proof_decl! {
            if raw.is_none() && id == FIRST_EPOCH {
                sponsor.value().holds_member_roles(member.1.key());
            }
            head.project_cohort(self, link_ns);
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            self.epoch_allocation_range(*ready);
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let ghost entered = view@;
            if raw.is_some() {
                carries_raw_single(raw.unwrap().token.multiset(), actor);
            }
            let tracked (ticket, handle) = member;
            let tracked (held, parked) = if raw.is_some() {
                (RecordSupport { raw, member: None }, Some(handle))
            } else {
                (RecordSupport { raw: None, member: Some(handle) }, None)
            };
            let tracked settled;
        }
        proof_with! { Tracked(&mut *view), Tracked(held), Ghost(1u64), Tracked(commit), Tracked(records), Tracked(epochs), Tracked(sponsor) => Tracked(settled) }
        self.settle_debt(id);
        proof_decl! {
            let tracked (support, settlement, paying_actor) = settled;
            if id == FIRST_EPOCH {
                mark.element().1.preserve_links(entered, view@);
            } else {
                self.project_record_at(id);
            }
            if actor.is_some() {
                carries_raw_single(support.snapshot().unwrap().token.multiset(), actor);
            }
            let ghost settled_view = view@;
            let ghost read;
        }
        let top = {
            proof_with! { Tracked(&mut *view), Tracked(mark), Tracked(observed), Tracked(&support), Ghost(available), Ghost(1u64), Ghost(link_ns) => Ghost(read) }
            self.record_slot(head, id)
        };
        proof_decl! {
            let ghost selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
            self.project_epoch_identity(epoch, selected.identity);
            if counter.is_some() {
                support.snapshot().unwrap().forward(counter.unwrap(), settled_view, view@, 1);
            }
            let tracked inline = if epoch == FIRST_EPOCH {
                head.initial_epoch.forward_initial(entered, view@);
                Some(EpochLifetime::inline(&head.initial_epoch, view@))
            } else { None };
            let tracked inline_origin = if inline.is_some() { Some(inline.tracked_borrow()) } else { None };
            let tracked origin = self.removal_origin(head, epoch, link_ns, observed.value().publication,
                inline_origin, counter, &support, view@);
            let tracked source = if counter.is_some() { Some((*counter.tracked_borrow(), &support)) } else { None };
            let ghost tip = observed.value().tip.1.unwrap();
            let ghost before_link = view@;
            tip.preserve(observed.value().view, view@);
            let tracked vacant = settlement.returned_sample();
            let tracked floor = if vacant.is_some() { Some(vacant.tracked_borrow()) } else { None };
            let tracked prepared;
        }
        let proposal = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(&origin), Ghost(head), Ghost(link_ns), Ghost(tip), Ghost(id), Tracked(source), Tracked(paying_actor), Tracked(floor) => Tracked(prepared) }
            self.propose_removal(top, available, epoch)
        };
        proof_decl! {
            let ghost allocation = prepared.2@.3;
            let ghost allocation_views = (prepared.2@.1, prepared.2@.2);
            let ghost before_cas = view@;
            if counter.is_some() {
                support.snapshot().unwrap().forward(counter.unwrap(), settled_view, view@, 1);
            }
            let tracked (handle, pinned) = if parked.is_some() {
                (parked.tracked_unwrap(), support.raw)
            } else {
                (support.member.tracked_unwrap(), None)
            };
            let tracked backed = (ticket, handle);
        }
        let Some(proposed) = proposal else {
            proof! {
                if vacant.is_some() {
                    let occupation = settlement.trace().returned.unwrap().0.occupation;
                    FreeIds::vacancy_persists(vacant.unwrap(), allocation.sweep.unwrap().first, occupation);
                }
            }
            return {
                proof_decl! { let tracked result = CohortRemoval {
                    settlement,
                    actor: prepared.5, transferred_candidate: None, retired_candidate: None, retainer: None, owner: None, retry: Some((backed, pinned)), epoch_permit: None, raw_permit: None, settled: None,
                    comparison: None, allocation, missed_words: prepared.3, allocation_views, proposed: None, compared: None, release: None,
                }; }
                proof_with! { |= Tracked(result) }
                None
            };
        };
        proof_decl! {
            let tracked candidate = prepared.1.tracked_unwrap();
            let tracked loan = prepared.4.tracked_unwrap();
            let tracked candidate_count = prepared.6.tracked_unwrap();
            let tracked inventory = self.free_records.inventory();
            self.project_record_at(proposed);
            self.record_startup_namespaces(*ready, proposed);
            let ghost published = candidate.0.value();
            if epoch != FIRST_EPOCH {
                self.project_counted_epoch(epoch, published.epoch);
            }
            assert(proposed != id);
            assert(self.encoding.valid(available, proposed));
            assert(self.encoding.record_id(proposed));
            assert(belongs_to(candidate.0, self.free_records.start_id(), proposed));
            assert(registered_publication(published, head.fast.tagged.registered_records()));
            assert(EpochRegistration::described_by(published));
            assert(EpochRegistration::from_record(published) == selected);
            assert(registered_epoch(published, head.fast.tagged.registered_epochs(), head.fast.tagged.inline_registration()));
            assert(CohortRecords::proposed_root(self.encoding, (available, id), (available, proposed),
                self.free_records.start_id(), CohortAction::Remove, Some(candidate), view@, self.backing_id()));
            let ghost proposed_origin = Some(((candidate.0.instance_id(), candidate.0.key()), candidate.0.value()));
            let tracked dependency = if pinned.is_some() {
                Some(RootDependency::raw(*counter.tracked_borrow(), pinned.tracked_borrow(), 1))
            } else { None };
            let tracked member_counter = if pinned.is_none() && counter.is_some() {
                Some(*counter.tracked_borrow())
            } else { None };
            let tracked edit = RootEdit { owner: None, fresh: None, ticket: Some(backed),
                observed: Some(observed.clone()), link: Some(prepared.0), adopted: None, read_view: before_link };
            assert(edit.offered(CohortAction::Remove, head.fast.tagged.inline_registration(), (available, id),
                self.encoding, head.fast.tagged.record_log_id(), self.free_records.start_id(), Some(candidate), view@));
            let tracked backing = self.allocator_backing();
            let tracked debts = self.allocator_debts();
            let tracked compared;
        }
        let replacement = self.encoding.pack(available, proposed);
        proof! {
            if replacement == expected {
                self.encoding.same_word((available, proposed), (available, id));
                assert(false);
            }
        }
        let changed = {
            proof_with! { Tracked(&mut *view), Tracked(Some(candidate)), Tracked(dependency), Tracked(member_counter),
            Ghost((available, id)), Ghost((available, proposed)), Ghost(CohortAction::Remove),
            Tracked(edit), Tracked(backing), Tracked(debts), Tracked(None), Tracked(None), Tracked(CohortActorEdit::unchanged()),
            Tracked(Some((inventory, loan, candidate_count))) => Tracked(compared) }
            head.fast.tagged.compare_cohort(expected, replacement)
        };
        proof_decl! { let ghost after_cas = view@; let ghost pair = Some((before_cas, after_cas)); }
        if changed.is_ok() {
            proof_decl! {
                let tracked effect = compared.4.tracked_unwrap();
                let tracked (admission, permit, right) = effect.released.tracked_unwrap();
                let tracked operation = if pinned.is_some() {
                    pinned.unwrap().forward(counter.unwrap(), before_cas, view@, 1);
                    pinned
                } else {
                    if admission.is_some() {
                        admission.unwrap().forward(counter.unwrap(), before_cas, view@, 1);
                    }
                    admission
                };
                assert(right.instance_id() == self.backing_id());
                assert(right.value().is_some() ==> compared.2.is_some());
                assert(right.value().is_some() ==> same_record_units(right.value().unwrap(), compared.2.unwrap()));
                let tracked released;
            }
            proof_with! { Tracked(view), Tracked(ready), Tracked(compared.2), Tracked(operation), Ghost(actor), Tracked(Some(right)) => Tracked(released) }
            self.release_removed_record(id, available);
            proof_decl! {
                let ghost owner = effect.owner.unwrap();
                owner.point.get_timestamp_monotonic(view@, after_cas);
                let tracked result = CohortRemoval {
                    settlement,
                    actor: compared.10, transferred_candidate: None, retired_candidate: None, retainer: None, owner: effect.owner, retry: None, epoch_permit: permit, raw_permit: released.1, settled: released.2,
                    comparison: Some(compared.0), allocation, missed_words: None, allocation_views, proposed: proposed_origin, compared: pair,
                    release: if released.0@.0.is_some() { Some((released.0@.0.unwrap(), released.0@.1)) } else { None },
                };
            }
            proof_with! { |= Tracked(result) }
            Some(top)
        } else {
            proof_decl! {
                let tracked rejected = compared.1.tracked_unwrap();
                rejected.1.forward(rejected.0.value(), rejected.0.key(), self.backing_id(), available, before_cas, view@);
                let tracked loan = compared.9.tracked_unwrap();
                let tracked released;
            }
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(rejected), Tracked(loan) => Tracked(released) }
            self.release_proposed_record(proposed, available);
            proof_decl! {
                let tracked retry = compared.3.tracked_unwrap().ticket.tracked_unwrap();
                if pinned.is_some() {
                    pinned.unwrap().forward(counter.unwrap(), before_cas, view@, 1);
                } else if id != FIRST_EPOCH {
                    retry.1.value().record().unwrap().forward(counter.unwrap(), before_cas, view@, 1);
                }
                if released.2@.is_some() {
                    let retainer = released.2@.unwrap();
                    let decrement = released.0@.0;
                    retainer.project(decrement, (self.slot_actor_id(), self.capacity()), (available + 1) as u64);
                }
                let tracked result = CohortRemoval {
                    settlement,
                    actor: Some(released.4), transferred_candidate: released.3, retired_candidate: released.1, retainer: released.2@, owner: None, retry: Some((retry, pinned)),
                    epoch_permit: None, raw_permit: None, settled: None, comparison: Some(compared.0),
                    allocation, missed_words: None, allocation_views, proposed: proposed_origin, compared: pair,
                    release: Some(released.0@),
                };
            }
            proof_with! { |= Tracked(result) }
            None
        }
    }

    #[allow(
        dead_code,
        reason = "proof client of the retry the unverified pop loop performs"
    )]
    #[verus_spec(slot =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(member): Tracked<BackedPop>, Tracked(raw): Tracked<Option<ReferenceUnits>>,
            Tracked(counter): Tracked<Option<&ReferenceCount>>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Ghost(actor): Ghost<Option<nat>>, Tracked(sponsor): Tracked<SlotActor>, Ghost(link_ns): Ghost<int>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            available > 0 && self.encoding.valid(available, id),
            expected == self.encoding.word(available, id), expected != UNINITIALIZED,
            observed.instance_id() == head.fast.tagged.record_log_id(),
            observed.value().describes(self.encoding, self.free_records.start_id(), (available, id)),
            observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, id)),
            old(view)@.contains(observed.value().view),
            tag(mark.element().1.word) == COHORT,
            head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.record_operations_ready(self, *ready),
            counter.is_some() == (id != FIRST_EPOCH),
            sponsor.instance_id() == self.slot_actor_id(),
            sponsor.value() == ActorPhase::for_member(member.1.key()),
            id == FIRST_EPOCH, raw.is_none(), member.1.value() == MemberMode::Direct(None),
            self.backing_catalog() == self.slot_actor_id(),
            actor.is_some() ==> actor.unwrap() == sponsor.key(),
            raw.is_some() == actor.is_some(), raw.is_some() ==> counter.is_some(),
            id == FIRST_EPOCH ==> epoch == FIRST_EPOCH,
            {
                let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
                &&& self.epoch_at(epoch, selected.identity)
                &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
                &&& member.0.domain() == selected.domain
                &&& member.1.instance_id() == self.backing_id()
                &&& member.1.key() == (MemberKey {
                    epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
                })
                &&& if epoch == FIRST_EPOCH {
                    head.initial_epoch.initial_seen(old(view)@)
                } else {
                    &&& epoch < self.epochs@.len()
                    &&& counter.is_some()
                    &&& counter.unwrap().namespace() != self.epochs@[epoch as int].ref_count().namespace()
                }
            },
            {
                let held = RecordSupport { raw, member: if raw.is_some() { None } else { Some(member.1) } };
                &&& self.debt_settlement_input(id, held, 1, commit, old(view)@)
                &&& raw.is_some() ==> {
                    &&& member.1.value() is Direct
                    &&& carries_raw(raw.unwrap().token.multiset(), actor)
                }
                &&& raw.is_none() && counter.is_some() ==> held.snapshot().unwrap().ordinary()
                &&& counter.is_some() ==> {
                    let publication = held.snapshot().unwrap();
                    &&& self.record_at(id) && id < self.records@.len()
                    &&& counter.unwrap() == self.records@[id as int].ref_count()
                    &&& counter.unwrap().namespace() != head.fast.tagged.namespace()
                    &&& Some(publication.publication.value()) == observed.value().publication
                    &&& Some((publication.publication.instance_id(), publication.birth)) == observed.value().identity
                    &&& publication.publication.value().binding.matches(&self.free_records, id)
                    &&& EpochRegistration::described_by(publication.publication.value())
                    &&& registered_epoch(publication.publication.value(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                }
            },
    )]
    pub(in crate::pool::banked_lifo) fn retry_inline_removal(
        &self,
        head: &LifoHead,
        expected: u64,
        available: u32,
        id: usize,
        epoch: usize,
    ) -> Option<u32> {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_inline_backing(self, link_ns);
            let ghost entered = view@;
            let tracked (ticket, handle) = member;
            let ghost selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
            self.project_epoch_identity(epoch, selected.identity);
            self.confirm_direct_pop_charge(*ready, id, selected.identity, None);
            let tracked inline = EpochLifetime::inline(&head.initial_epoch, view@);
            let tracked retained;
        }
        proof_with! { Tracked(&mut *view), Tracked(Some(&inline)), Tracked(handle), Tracked(None), Tracked(None) => Tracked(retained) }
        self.retain_epoch_from_record(id, epoch);
        proof_decl! {
            head.initial_epoch.forward_initial(entered, view@);
            mark.element().1.preserve_links(entered, view@);
            let tracked (_lifetime, _units, handle) = retained;
            ActorPhase::holds_own_member(handle.key());
            let tracked uncount_credit = create_open_invariant_credit();
            let tracked direct = self.uncount_released(sponsor, &handle, uncount_credit);
            let tracked removal;
        }
        proof_with! { Tracked(view), Tracked(ready), Tracked(mark), Tracked(observed), Tracked((ticket, handle)), Tracked(None),
        Tracked(None), Tracked(commit), Ghost(None), Tracked(direct), Ghost(link_ns) => Tracked(removal) }
        self.remove_pinned(head, expected, available, id, epoch)
    }

    #[allow(
        dead_code,
        reason = "proof client of the retry the unverified pop loop performs"
    )]
    #[verus_spec(slot =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(member): Tracked<BackedPop>, Tracked(raw): Tracked<Option<ReferenceUnits>>,
            Tracked(counter): Tracked<Option<&ReferenceCount>>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Ghost(actor): Ghost<Option<nat>>, Tracked(sponsor): Tracked<SlotActor>, Ghost(link_ns): Ghost<int>,
            Tracked(charge): Tracked<epoch_charges::slots>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            available > 0 && self.encoding.valid(available, id),
            expected == self.encoding.word(available, id), expected != UNINITIALIZED,
            observed.instance_id() == head.fast.tagged.record_log_id(),
            observed.value().describes(self.encoding, self.free_records.start_id(), (available, id)),
            observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, id)),
            old(view)@.contains(observed.value().view),
            tag(mark.element().1.word) == COHORT,
            head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.record_operations_ready(self, *ready),
            counter.is_some() == (id != FIRST_EPOCH),
            sponsor.instance_id() == self.slot_actor_id(),
            sponsor.value() == ActorPhase::for_member(member.1.key()),
            raw.is_some(), id != FIRST_EPOCH, epoch != FIRST_EPOCH, record != FIRST_EPOCH,
            self.backing_catalog() == self.slot_actor_id(), self.record_at(record),
            member.1.value().record().is_some(),
            member.1.value().record().unwrap().acquired(self.records@[record as int].ref_count(), old(view)@, 1),
            member.1.value().record().unwrap().ordinary(),
            member.1.value().record().unwrap().publication.value().epoch == member.1.key().epoch,
            self.records@[record as int].ref_count().namespace() != self.epochs@[epoch as int].ref_count().namespace(),
            charge.instance_id() == self.backing_budget(),
            self.records@.len() <= charge.element() < self.epochs@.len(),
            actor.is_some() ==> actor.unwrap() == sponsor.key(),
            raw.is_some() == actor.is_some(), raw.is_some() ==> counter.is_some(),
            id == FIRST_EPOCH ==> epoch == FIRST_EPOCH,
            {
                let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
                &&& self.epoch_at(epoch, selected.identity)
                &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
                &&& member.0.domain() == selected.domain
                &&& member.1.instance_id() == self.backing_id()
                &&& member.1.key() == (MemberKey {
                    epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
                })
                &&& if epoch == FIRST_EPOCH {
                    head.initial_epoch.initial_seen(old(view)@)
                } else {
                    &&& epoch < self.epochs@.len()
                    &&& counter.is_some()
                    &&& counter.unwrap().namespace() != self.epochs@[epoch as int].ref_count().namespace()
                }
            },
            {
                let held = RecordSupport { raw, member: if raw.is_some() { None } else { Some(member.1) } };
                &&& self.debt_settlement_input(id, held, 1, commit, old(view)@)
                &&& raw.is_some() ==> {
                    &&& carries_raw(raw.unwrap().token.multiset(), actor)
                }
                &&& raw.is_none() && counter.is_some() ==> held.snapshot().unwrap().ordinary()
                &&& counter.is_some() ==> {
                    let publication = held.snapshot().unwrap();
                    &&& self.record_at(id) && id < self.records@.len()
                    &&& counter.unwrap() == self.records@[id as int].ref_count()
                    &&& counter.unwrap().namespace() != head.fast.tagged.namespace()
                    &&& Some(publication.publication.value()) == observed.value().publication
                    &&& Some((publication.publication.instance_id(), publication.birth)) == observed.value().identity
                    &&& publication.publication.value().binding.matches(&self.free_records, id)
                    &&& EpochRegistration::described_by(publication.publication.value())
                    &&& registered_epoch(publication.publication.value(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                }
            },
    )]
    pub(in crate::pool::banked_lifo) fn retry_counted_removal(
        &self,
        head: &LifoHead,
        expected: u64,
        available: u32,
        id: usize,
        epoch: usize,
        record: usize,
    ) -> Option<u32> {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_inline_backing(self, link_ns);
            let ghost entered = view@;
            let tracked (ticket, handle) = member;
            let ghost selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
            self.project_epoch_identity(epoch, selected.identity);
            self.epoch_allocation_range(*ready);
            let tracked epochs = ready.borrow_epochs();
            self.confirm_direct_pop_charge(*ready, epoch, selected.identity, Some(charge));
            let tracked retained;
        }
        proof_with! { Tracked(&mut *view), Tracked(None), Tracked(handle), Tracked(Some(charge)), Tracked(Some(epochs)) => Tracked(retained) }
        self.retain_epoch_from_record(record, epoch);
        proof_decl! {
            let tracked (_lifetime, units, handle) = retained;
            let ghost identity = handle.key().epoch;
            self.confirm_counted_epoch_at(*ready, identity);
            let tracked records = ready.borrow_records();
            let tracked released;
        }
        proof_with! { Tracked(&mut *view), Tracked(units), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None), Tracked(None),
        Tracked(Some(UnitRow::Departing(handle))) => Tracked(released) }
        self.release_record(record, 1);
        proof_decl! {
            let tracked handle = match released.7.tracked_unwrap() {
                SettledRow::Direct(handle) => handle,
                SettledRow::Completed(_) => proof_from_false(),
            };
            ActorPhase::holds_own_member(handle.key());
            let tracked uncount_credit = create_open_invariant_credit();
            if raw.is_some() {
                raw.unwrap().forward(counter.unwrap(), entered, view@, 1);
            }
            mark.element().1.preserve_links(entered, view@);
            let tracked direct = self.uncount_released(sponsor, &handle, uncount_credit);
            let tracked removal;
        }
        proof_with! { Tracked(view), Tracked(ready), Tracked(mark), Tracked(observed), Tracked((ticket, handle)), Tracked(raw),
        Tracked(counter), Tracked(commit), Ghost(actor), Tracked(direct), Ghost(link_ns) => Tracked(removal) }
        self.remove_pinned(head, expected, available, id, epoch)
    }

    /// The first loop of a counted Pop that has not pinned: a winning removal lets the enrolled actor reach its slot.
    #[allow(
        dead_code,
        reason = "proof client of the first removal loop the unverified pop loop performs"
    )]
    #[verus_spec(slot =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(member): Tracked<BackedPop>, Tracked(raw): Tracked<Option<ReferenceUnits>>,
            Tracked(counter): Tracked<Option<&ReferenceCount>>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Ghost(actor): Ghost<Option<nat>>, Tracked(sponsor): Tracked<SlotActor>, Ghost(link_ns): Ghost<int>
            -> returning: Tracked<Option<SlotActor>>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            available > 0 && self.encoding.valid(available, id),
            expected == self.encoding.word(available, id), expected != UNINITIALIZED,
            observed.instance_id() == head.fast.tagged.record_log_id(),
            observed.value().describes(self.encoding, self.free_records.start_id(), (available, id)),
            observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, id)),
            old(view)@.contains(observed.value().view),
            tag(mark.element().1.word) == COHORT,
            head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.record_operations_ready(self, *ready),
            counter.is_some() == (id != FIRST_EPOCH),
            sponsor.instance_id() == self.slot_actor_id(),
            sponsor.value() == ActorPhase::for_member(member.1.key()),
            raw.is_none(), id != FIRST_EPOCH, self.backing_catalog() == self.slot_actor_id(),
            self.slot_actor_capacity() == self.capacity(),
            actor.is_some() ==> actor.unwrap() == sponsor.key(),
            raw.is_some() == actor.is_some(), raw.is_some() ==> counter.is_some(),
            id == FIRST_EPOCH ==> epoch == FIRST_EPOCH,
            {
                let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
                &&& self.epoch_at(epoch, selected.identity)
                &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
                &&& member.0.domain() == selected.domain
                &&& member.1.instance_id() == self.backing_id()
                &&& member.1.key() == (MemberKey {
                    epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
                })
                &&& if epoch == FIRST_EPOCH {
                    head.initial_epoch.initial_seen(old(view)@)
                } else {
                    &&& epoch < self.epochs@.len()
                    &&& counter.is_some()
                    &&& counter.unwrap().namespace() != self.epochs@[epoch as int].ref_count().namespace()
                }
            },
            {
                let held = RecordSupport { raw, member: if raw.is_some() { None } else { Some(member.1) } };
                &&& self.debt_settlement_input(id, held, 1, commit, old(view)@)
                &&& raw.is_some() ==> {
                    &&& member.1.value() is Direct
                    &&& carries_raw(raw.unwrap().token.multiset(), actor)
                }
                &&& raw.is_none() && counter.is_some() ==> held.snapshot().unwrap().ordinary()
                &&& counter.is_some() ==> {
                    let publication = held.snapshot().unwrap();
                    &&& self.record_at(id) && id < self.records@.len()
                    &&& counter.unwrap() == self.records@[id as int].ref_count()
                    &&& counter.unwrap().namespace() != head.fast.tagged.namespace()
                    &&& Some(publication.publication.value()) == observed.value().publication
                    &&& Some((publication.publication.instance_id(), publication.birth)) == observed.value().identity
                    &&& publication.publication.value().binding.matches(&self.free_records, id)
                    &&& EpochRegistration::described_by(publication.publication.value())
                    &&& registered_epoch(publication.publication.value(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                }
            },
        ensures
            returning@.is_some() == slot.is_some(),
            returning@.is_some() ==> {
                &&& returning@.unwrap().instance_id() == sponsor.instance_id()
                &&& returning@.unwrap().key() == sponsor.key()
                &&& returning@.unwrap().value() == ActorPhase::Returning(slot.unwrap())
            },
    )]
    pub(in crate::pool::banked_lifo) fn first_loop_removal(
        &self,
        head: &LifoHead,
        expected: u64,
        available: u32,
        id: usize,
        epoch: usize,
    ) -> Option<u32> {
        proof_decl! {
            let ghost key = member.1.key();
            let tracked removal;
        }
        let result = {
            proof_with! { Tracked(view), Tracked(ready), Tracked(mark), Tracked(observed), Tracked(member), Tracked(raw),
            Tracked(counter), Tracked(commit), Ghost(actor), Tracked(sponsor), Ghost(link_ns) => Tracked(removal) }
            self.remove_pinned(head, expected, available, id, epoch)
        };
        proof_decl! {
            let tracked mut returning = None;
            if result.is_some() {
                let tracked credit = create_open_invariant_credit();
                let tracked backing = self.allocator_backing();
                let tracked catalog = self.slot_actor_catalog();
                let tracked settled = removal.settled.tracked_unwrap();
                let tracked enrolled = removal.actor.tracked_unwrap();
                let tracked moved;
                open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    moved = BackingPred::checkout_enrolled(&mut registered, catalog, enrolled, &settled, key, result.unwrap());
                });
                returning = Some(moved);
            }
        }
        proof_with! { |= Tracked(returning) }
        result
    }
}
