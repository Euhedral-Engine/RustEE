// verus: proven
//! The first push after observing an empty cohort.

#[cfg(verus_keep_ghost)]
use super::super::dispatch::SlotCustody;
#[cfg(verus_keep_ghost)]
use super::super::free_ids::{CandidateLoan, FreeIds, ceil_words};
use super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::tagged::census::CensusSource;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::RootEdit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::cohort_actors::CohortActorEdit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::{EpochLifetime, RetainOrigin};
#[cfg(verus_keep_ghost)]
use super::super::trusted::inventory::bitmap_inventory;
#[cfg(verus_keep_ghost)]
use super::super::trusted::rejected_records::covers_handoff;
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::startup::BankedReady;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{
    ActorPhase, CohortRoots, RosterInvariant, create_open_invariant_credit,
};
#[cfg(verus_keep_ghost)]
use super::super::word::UNINITIALIZED;
use super::super::{BankedLifo, END, LifoHead, NO_DEBT};
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::Acquire;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, update_fail};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::FirstPush;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

impl BankedLifo {
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn first_push_result(
        &self, head: &LifoHead, node: &NextLink, slot: u32, expected: u64,
        input: SlotCustody, earlier: CohortRoots::messages, floor: Option<&bitmap_inventory::samples>,
        entered: ThreadView, finished: ThreadView, pushed: bool, receipt: FirstPush,
    ) -> bool {
        &&& finished.contains(receipt.reserved) && receipt.reserved.contains(entered)
        &&& receipt.retry.is_some() == !pushed
        &&& !pushed ==> self.holds_slot(slot, receipt.retry.unwrap(), ActorPhase::Reserved(slot), finished)
            && receipt.retry.unwrap().0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), finished)
            && receipt.retry.unwrap().1 == input.1
        &&& receipt.settlement.is_some() == receipt.allocation.claim.is_some()
        &&& receipt.epoch_revision.is_some() == receipt.settlement.is_some()
        &&& self.epoch_paid(receipt.retries.len(), receipt.epoch_counts)
        &&& receipt.epoch_revision.is_some() ==> {
            let epoch = receipt.epoch_revision.unwrap();
            &&& epoch.instance_id() == self.free_epochs.inventory_id()
            &&& epoch.key() == epoch.value().revision && epoch.value().counted()
            &&& epoch.value().change.is_some() && !epoch.value().change.unwrap().available
            &&& epoch.value().changed_birth == Some(epoch.key())
        }
        &&& receipt.link.is_some() == receipt.settlement.is_some()
        &&& receipt.retired.is_some() == receipt.settlement.is_some()
        &&& receipt.miss.is_some() == receipt.settlement.is_none()
        &&& receipt.failed.is_some() == (receipt.settlement.is_some() && !pushed)
        &&& if receipt.settlement.is_none() {
            let bound = self.encoding.physical_bound(1) as usize;
            let scan = receipt.allocation;
            &&& receipt.handoff.is_none() && receipt.revision.is_none()
            &&& !pushed && scan.sweep.is_some() && finished == receipt.reserved
            &&& floor.is_some() ==> floor.unwrap().key() <= receipt.miss.unwrap().1.key()
            &&& receipt.census.captured(receipt.miss.unwrap(), scan.sweep.unwrap())
            &&& receipt.census.retry_cause(&self.free_records, earlier, scan.sweep.unwrap())
            &&& receipt.retries.len() == 0 && receipt.retry.unwrap().0 == input.0
            &&& self.free_records.missed(bound, ceil_words(bound as nat), scan.inspected)
            &&& self.free_records.completed(bound, scan.inspected, scan.sweep.unwrap())
            &&& FreeIds::scanned_in(scan.inspected, entered, finished)
            &&& scan.sweep.unwrap().witnessed(self.free_records.inventory_id(), bound as nat)
            &&& floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), scan.sweep.unwrap().first)
        } else {
            let result = receipt.settlement.unwrap();
            let claim = receipt.allocation.claim.unwrap();
            let cas = result.comparison;
            let link = receipt.link.unwrap();
            let charge = receipt.retired.unwrap().charge();
            &&& link.id == input.0.write.instance_id() && link.point.loc() == node.loc()
            &&& link.witnessed() && link.write.successor == END && link.write.at > input.0.write.value().at
            &&& claim.revision.value().change.unwrap().record_sponsor == Some((input.1.instance_id(), input.1.key()))
            &&& self.witnessed_record_claim(claim.key.index, self.encoding.physical_bound(1) as usize,
                claim, entered, receipt.reserved)
            &&& self.epoch_retries(receipt.retries, receipt.reserved, receipt.last_scan)
            &&& charge.instance_id() == self.backing_budget() && charge.element() == 2 * self.capacity() + input.1.key()
            &&& receipt.last_scan.contains(receipt.reserved) && receipt.before_release.contains(receipt.last_scan)
            &&& receipt.compared_from.contains(receipt.before_release)
            &&& cas.before.loc() == head.fast.tagged.cohort_loc() && cas.after.loc() == cas.before.loc()
            &&& result.compared.contains(receipt.compared_from) && finished.contains(result.compared)
            &&& cas.roots.is_some() == pushed && cas.failed.is_some() == !pushed
            &&& result.counted(self)
            &&& result.release.is_some() == !pushed
            &&& result.handoff == receipt.handoff && result.revision == receipt.revision
            &&& if pushed {
                let installed = cas.roots.unwrap().1.value();
                &&& CandidateLoan::installation_witness(claim.bit.occupation_id(), &head.fast.tagged,
                    cas, receipt.compared_from, finished)
                &&& result.handoff.is_none() && result.revision.is_none()
                &&& cas.roots.unwrap().0.value().describes(self.encoding, self.free_records.start_id(), (0, self.encoding.empty_id()))
                &&& installed.describes(self.encoding, self.free_records.start_id(), (1, claim.key.index))
                &&& installed.tip == (slot, receipt.link) && link.seen(installed.view)
                &&& installed.publication.is_some()
                &&& installed.publication.unwrap().binding.occupation == claim.bit.occupation_id()
                &&& installed.publication.unwrap().fields.slot.point.hist()
                    .get_value(installed.publication.unwrap().fields.slot.last) == Some(slot)
                &&& receipt.retired.unwrap().matches(installed.publication.unwrap().epoch, charge.element())
                &&& receipt.retired.unwrap().witnessed(installed.publication.unwrap().epoch.key.refs.0, &self.free_epochs,
                    installed.publication.unwrap().epoch.index(), receipt.before_release, receipt.compared_from)
            } else {
                let (dec, returned) = result.release.unwrap();
                &&& receipt.failed == cas.failed
                &&& cas.failed.unwrap().key() == cas.event.load_timestamp
                &&& cas.failed.unwrap().value().word != expected
                &&& cas.failed.unwrap().instance_id() == head.fast.tagged.record_log_id()
                &&& update_fail(cas.before, cas.after, receipt.compared_from, result.compared,
                    cas.failed.unwrap().value().word, Acquire, cas.event)
                &&& dec.subject.1.binding.occupation == claim.bit.occupation_id()
                &&& receipt.retired.unwrap().matches(dec.subject.1.epoch, charge.element())
                &&& receipt.retired.unwrap().witnessed(dec.subject.1.epoch.key.refs.0, &self.free_epochs,
                    dec.subject.1.epoch.index(), receipt.before_release, receipt.compared_from)
                &&& dec.witnessed(self.records@[claim.key.index as int].ref_count(), 2, result.compared)
                &&& finished.contains(dec.view)
                &&& returned.is_some() == (dec.before == 2)
                &&& returned.is_some() == dec.zero.is_some()
                &&& result.retainer.is_some() == returned.is_none()
                &&& receipt.revision.is_some() == returned.is_some()
                &&& receipt.handoff.is_some() == returned.is_none()
                &&& if returned.is_some() {
                    let (bit, released) = returned.unwrap();
                    &&& released.contains(dec.view)
                    &&& bit.occupation == claim.bit.occupation_id()
                    &&& self.free_records.released_at_revision(claim.key.index, bit, receipt.revision.unwrap(), released, finished)
                } else {
                    &&& finished == dec.view
                    &&& result.retainer.unwrap().witnessed(dec, (self.slot_actor_id(), self.capacity()), 2)
                    &&& covers_handoff(receipt.handoff.unwrap(), self.backing_id(), dec, result.retainer.unwrap())
                }
                &&& receipt.retry.unwrap().0.publication() == link
                &&& receipt.retry.unwrap().0.write.value().successor == END
            }
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(pushed =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(epoch_grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::EpochGrant>,
            Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(authority): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>,
            Tracked(earlier): Tracked<&CohortRoots::messages>,
            Tracked(floor): Tracked<Option<&bitmap_inventory::samples>>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>,
            Ghost(active): Ghost<super::super::cohort_admission::proof::verus::execution::Call>
            -> receipt: Tracked<FirstPush>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            old(epoch_grant).instance_id() == self.slot_actor_id(), old(epoch_grant).count() == 1,
            old(grant).instance_id() == self.slot_actor_id(), old(grant).count() == 1,
            active.starting(*self, *head),
            head.uses(self, link_ns), head.record_operations_ready(self, *ready),
            self.epoch_storage_started(*ready), self.owns_debt_registry(), self.quota_layout(self.capacity()),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            input.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), old(view)@),
            slot < self.links@.len(), *node == self.links@[slot as int],
            expected == self.encoding.word(0, self.encoding.empty_id()), expected != UNINITIALIZED,
            authority.constant() == (self.slot_actor_id(), self.capacity()),
            earlier.instance_id() == head.fast.tagged.record_log_id(), earlier.value().word == expected,
            earlier.value().identity.is_none(),
            head.census_ready(self, *authority),
            authority.namespace() != head.cohort_namespace(), authority.namespace() != self.backing_namespace(),
            floor.is_some() ==> self.encoding.physical_bound(1) > 0
                && floor.unwrap().instance_id() == self.free_records.inventory_id(),
        ensures
            final(epoch_grant).instance_id() == self.slot_actor_id(), final(epoch_grant).count() == final(grant).count(),
            self.epoch_paid(receipt@.retries.len(), receipt@.epoch_counts),
            final(grant).instance_id() == self.slot_actor_id(),
            final(grant).count() == if receipt@.miss.is_some() { 1nat } else { 0nat },
            final(view)@.contains(old(view)@),
            if pushed {
                &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, 1int)
                &&& old(access).installed(*final(access), head.fast.tagged.actor_registration().1, slot)
            } else {
                *final(access) == *old(access)
            },
            receipt@.retry.is_some() == !pushed,
            !pushed ==> self.holds_slot(slot, receipt@.retry.unwrap(), ActorPhase::Reserved(slot), final(view)@)
                && receipt@.retry.unwrap().0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
                && receipt@.retry.unwrap().1 == input.1,
            self.first_push_result(head, node, slot, expected, input, *earlier, floor, old(view)@, final(view)@, pushed, receipt@),
    )]
    pub(in crate::pool::banked_lifo) fn try_first_push(
        &self,
        head: &LifoHead,
        node: &NextLink,
        slot: u32,
        expected: u64,
    ) -> bool {
        proof_decl! {
            reveal(BankedLifo::first_push_result);
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_link(self, slot, link_ns);
            self.project_record_storage(*ready);
            self.project_quota_layout(self.capacity());
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            let tracked (mut owner, actor, idle) = input;
            let tracked source = self.push_source(head, *ready, authority, None, link_ns, entered);
            let tracked source = CensusSource { floor, raw: Some(&idle), ..source };
            let tracked snapshot = head.fast.tagged.allocation_census(
                source, earlier, actor, None,
                create_open_invariant_credit(), create_open_invariant_credit(),
                create_open_invariant_credit(), create_open_invariant_credit(),
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            let ghost key = (self.slot_actor_id(), head.fast.tagged.actor_registration().1, head.fast.tagged.history_id());
            let ghost pair = choose|pair: (u32, usize)| self.encoding.valid(pair.0, pair.1)
                && #[trigger] self.encoding.word(pair.0, pair.1) == snapshot.0.value().word
                && snapshot.1.at(source, key, self.capacity(), pair.0, snapshot.0);
            let tracked current_floor = snapshot.1.record_snapshot();
            let tracked actor = snapshot.2;
            let tracked (charge, suspended) = self.charge_push(ready, &actor, slot, idle, create_open_invariant_credit());
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked attempt;
        }
        let proposed = {
            proof_with! { Tracked(&mut *grant), Tracked(&mut *view), Tracked(records), Tracked(Some(current_floor)), Tracked(actor) => Tracked(attempt) }
            self.try_allocate_record(1)
        };
        proof_decl! {
            let ghost reserved = view@;
            let ghost allocation = attempt.0;
        }
        let Some(proposed) = proposed else {
            proof_decl! {
                self.explain_record_miss(&snapshot.1, source, *earlier, pair, (0, self.encoding.empty_id()),
                    1, Some(input.1.key()), allocation);
                if floor.is_some() {
                    FreeIds::compose_floors(*floor.unwrap(), *current_floor, allocation.sweep.unwrap().first);
                }
                let tracked idle = self.resume_push(ready, charge, suspended, create_open_invariant_credit());
                owner.point.get_timestamp_monotonic(view@, entered);
                owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), entered, view@);
                let tracked miss = self.free_records.retain_miss(&snapshot.1, &snapshot.0,
                    self.encoding.physical_bound(1) as usize, allocation.sweep.unwrap(), &attempt.0.inspected);
                let tracked missed = FirstPush {
                    epoch_revision: None,
                    miss: Some(miss), failed: None,
                    census: snapshot.1,
                    allocation, reserved, retries: Seq::empty(), epoch_counts: None, last_scan: reserved, link: None, before_release: reserved, retired: None,
                    compared_from: reserved, settlement: None, handoff: None, revision: None,
                    retry: Some((owner, attempt.2.tracked_unwrap(), idle)),
                };
            }
            return {
                proof_with! { |= Tracked(missed) }
                false
            };
        };
        proof_decl! {
            let tracked claim = attempt.0.claim.tracked_unwrap();
            let tracked loan = attempt.1.tracked_unwrap();
            let ghost waiting = active.reserve(*self, *head, claim.revision,
                (actor.instance_id(), actor.key()), charge.element());
            self.project_record_at(proposed);
            let tracked fee = epoch_grant.split(1);
            let tracked started;
        }
        let epoch = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(charge), Ghost(waiting), Tracked(fee) => Tracked(started) }
            self.new_epoch()
        };
        proof_decl! {
            let ghost before_link = view@;
            owner.point.get_timestamp_monotonic(view@, entered);
            let tracked lifetime = EpochLifetime::counted(started.0.lease, self.epochs@[epoch as int].key(), view@);
            self.confirm_counted_epoch_at(*ready, lifetime.identity());
            let ghost written;
        }
        proof_with! { Tracked(&mut *view), Tracked(&mut owner) => Ghost(written) }
        node.store(END);
        proof_decl! {
            let ghost link = Some(owner.publication());
            let ghost linked = view@;
            lifetime.forward(before_link, linked);
            claim.vacancy.forward(claim.key, reserved, linked);
            let tracked origin = RetainOrigin::Lifetime(&lifetime);
            let tracked published;
        }
        proof_with! { Tracked(rise), Tracked(&mut *view), Tracked(claim.vacancy), Tracked(records), Tracked(claim.bit),
        Tracked(&origin), Tracked(Some(epochs)) => Tracked(published) }
        self.write_record(proposed, slot, epoch, 1, NO_DEBT);
        proof_decl! {
            let ghost before_release = view@;
            let tracked released;
        }
        proof_with! { Tracked(&mut *view), Tracked(lifetime), Tracked(epochs) => Tracked(released) }
        self.release_epoch(epoch);
        proof_decl! {
            let ghost retired = released;
            let tracked returned = released.tracked_unwrap().into_charge();
            let tracked idle = self.resume_push(ready, returned, suspended, create_open_invariant_credit());
            let ghost compared_from = view@;
            owner.point.get_timestamp_monotonic(compared_from, linked);
            owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), entered, compared_from);
            let tracked edit = RootEdit { owner: Some(owner), fresh: Some(started.0.pending),
                ticket: None, observed: None, link: None, adopted: None, read_view: before_release };
            let tracked token = access.take_out();
            let tracked actors = CohortActorEdit { actor: None, idle: Some(idle), authority: Some(authority), access: Some(token) };
            let tracked proposal = (published.2, published.0, published.3);
            let ghost previous = (0u32, self.encoding.empty_id());
            let tracked settled;
        }
        let pushed = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Ghost(previous), Tracked(proposal), Tracked(edit),
            Tracked(None), Tracked(None), Tracked(actors), Tracked(loan), Tracked(ready), Tracked(published.4), Tracked(None) => Tracked(settled) }
            self.settle_push(head, expected, 1, proposed)
        };
        proof_decl! {
            let ghost settlement = Some(settled);
            access.put_back(settled.access.tracked_unwrap());
            let tracked retry = if pushed { None } else {
                let tracked owner = settled.retry.tracked_unwrap().owner.tracked_unwrap();
                owner.point.get_timestamp_monotonic(view@, compared_from);
                owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), compared_from, view@);
                Some((owner, settled.actor.tracked_unwrap(), settled.idle.tracked_unwrap()))
            };
            let tracked receipt = FirstPush {
                epoch_revision: Some(started.0.revision),
                miss: None, failed: settled.comparison.failed,
                    census: snapshot.1,
                allocation, reserved, retries: started.2@, epoch_counts: started.3@, last_scan: started.1@, link, before_release, retired, compared_from, settlement, retry,
                revision: settled.revision, handoff: settled.handoff,
            };
        }
        proof_with! { |= Tracked(receipt) }
        pushed
    }
}
