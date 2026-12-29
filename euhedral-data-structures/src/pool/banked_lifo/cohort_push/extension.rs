// verus: proven
//! Preparing a replacement root for a nonempty cohort.

#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::free_ids::{CandidateLoan, FreeIds, ceil_words};
use super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::{EpochRegistration, root_epoch};
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::RecordSupport;
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::owns_write;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::RetainOrigin;
#[cfg(verus_keep_ghost)]
use super::super::trusted::inventory::{WordObservation, bitmap_inventory};
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::{
    CohortAction, CohortRecords, RootProposal, registered_epoch,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::startup::{BankedReady, RecordAllocation};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{CohortRoots, LinkOwner, MarkObservation, SlotActor};
#[cfg(verus_keep_ghost)]
use super::super::word::COHORT;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(id =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
            Tracked(source): Tracked<&RecordSupport>, Tracked(count): Tracked<Option<&ReferenceCount>>,
            Tracked(origin): Tracked<&RetainOrigin>,
            Tracked(owner): Tracked<&mut LinkOwner>, Tracked(actor): Tracked<SlotActor>,
            Tracked(floor): Tracked<Option<&bitmap_inventory::samples>>,
            Ghost(link_ns): Ghost<int>
        -> receipt: Tracked<(Ghost<RecordAllocation>, Option<(CandidateLoan, RootProposal, &'a ReferenceCount)>, Option<SlotActor>, Ghost<ThreadView>, Option<Map<nat, WordObservation>>)>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            old(grant).instance_id() == self.slot_actor_id(), old(grant).count() == 1,
            head.uses(self, link_ns), self.record_allocation_shape(), self.epoch_storage_started(*ready),
            self.free_records.started(ready.record_registration().0),
            self.free_records.inventory_namespace() != self.backing_namespace(),
            0 < available < self.capacity(), self.encoding.valid(available, previous),
            previous != self.encoding.empty_id(), slot < self.capacity(), slot < self.links@.len(),
            *node == self.links@[slot as int],
            floor.is_some() ==> self.encoding.physical_bound((available + 1) as u32) > 0
                && floor.unwrap().instance_id() == self.free_records.inventory_id(),
            node.current_write_seen(*old(owner), old(view)@),
            actor.instance_id() == self.slot_actor_id(), CandidateLoan::accepts(actor),
            observed.instance_id() == head.fast.tagged.record_log_id(),
            observed.value().describes(self.encoding, self.free_records.start_id(), (available, previous)),
            observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, previous)),
            count.is_none() == (previous == FIRST_EPOCH),
            source.member.is_none(),
            if previous == FIRST_EPOCH {
                &&& tag(mark.element().1.word) == COHORT
                &&& head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@)
                &&& source.snapshot().is_none()
                &&& origin.identity() == head.fast.tagged.inline_registration().identity
                &&& Some(origin.reset()) == head.fast.tagged.inline_registration().inline_reset
                &&& head.initial_epoch.initial_seen(old(view)@)
                &&& origin.record_namespace().is_none()
            } else {
                let record = self.records@[previous as int];
                &&& self.record_at(previous) && count.unwrap() == record.ref_count()
                &&& self.backing_namespace() != record.namespace()
                &&& self.backing_namespace() != record.ref_count().namespace()
                &&& source.snapshot().is_some() && source.for_registry(self.backing_id())
                &&& source.snapshot().unwrap().acquired(record.ref_count(), old(view)@, 1)
                &&& Some(source.snapshot().unwrap().publication.value()) == observed.value().publication
                &&& registered_epoch(source.snapshot().unwrap().publication.value(), self.free_epochs.keys(),
                    head.fast.tagged.inline_registration())
                &&& Some((source.snapshot().unwrap().publication.instance_id(), source.snapshot().unwrap().birth)) == observed.value().identity
                &&& origin.identity() == source.snapshot().unwrap().publication.value().epoch
                &&& origin.reset() == source.snapshot().unwrap().publication.value().epoch_reset
            },
            self.epoch_at(origin.identity().index(), origin.identity()), origin.seen(self.backing_id(), old(view)@),
            origin.record_namespace().is_some() ==> {
                let epoch = origin.identity().index();
                &&& epoch != FIRST_EPOCH && epoch < self.epochs@.len()
                &&& origin.record_namespace().unwrap() != self.backing_namespace()
                &&& origin.record_namespace().unwrap() != self.epochs@[epoch as int].ref_count().namespace()
                &&& origin.record_namespace().unwrap() != self.free_epochs.inventory_namespace()
            },
        ensures
            final(grant).instance_id() == self.slot_actor_id(),
            final(grant).count() == if id.is_none() { 1nat } else { 0nat },
            final(view)@.contains(receipt@.3@) && receipt@.3@.contains(old(view)@),
            node.current_write_seen(*final(owner), final(view)@),
            final(owner).payload == old(owner).payload,
            origin.seen(self.backing_id(), final(view)@),
            count.is_some() ==> source.raw.unwrap().acquired(count.unwrap(), final(view)@, 1),
            id.is_none() == receipt@.4.is_some(),
            id.is_none() ==> receipt@.4.unwrap() == receipt@.0@.inspected,
            id.is_some() == receipt@.1.is_some(),
            receipt@.2 == if id.is_none() { Some(actor) } else { None },
            if id.is_some() {
                let index = id.unwrap();
                let (loan, proposal, counter) = receipt@.1.unwrap();
                let claim = receipt@.0@.claim.unwrap();
                let bound = self.encoding.physical_bound((available + 1) as u32) as usize;
                &&& receipt@.0@.claim.is_some() && receipt@.0@.sweep.is_none()
                &&& self.witnessed_record_claim(index, bound, claim, old(view)@, receipt@.3@)
                &&& loan.issued(actor, claim.bit, claim.revision)
                &&& loan.belongs_to(self.free_records.inventory_id(), self.free_records.proposal_registry())
                &&& loan.occupation() == proposal.0.value().binding.occupation
                &&& owns_write(self.link_directory(), slot as nat, *final(owner), final(view)@)
                &&& final(owner).write.value().successor == observed.value().tip.0
                &&& final(owner).write.value().at > old(owner).write.value().at
                &&& counter == self.records@[index as int].ref_count()
                &&& proposal.0.value().initial_references() == available as nat + 2
                &&& proposal.0.instance_id() == proposal.0.value().binding.key.refs.1
                &&& proposal.0.value().binding.key == self.records@[index as int].key()
                &&& proposal.0.value().binding.matches(&self.free_records, index)
                &&& proposal.0.value().view == final(view)@
                &&& proposal.0.value().fields.slot.point.hist().get_value(proposal.0.value().fields.slot.last) == Some(slot)
                &&& proposal.0.value().epoch == origin.identity() && proposal.0.value().epoch_reset == origin.reset()
                &&& EpochRegistration::described_by(proposal.0.value())
                &&& EpochRegistration::from_record(proposal.0.value())
                    == root_epoch(head.fast.tagged.inline_registration(), observed.value().publication)
                &&& registered_epoch(proposal.0.value(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                &&& CohortRecords::proposed_root(self.encoding, (available, previous), ((available + 1) as u32, index),
                    self.free_records.start_id(), CohortAction::Push, Some(proposal), final(view)@, self.backing_id())
            } else {
                let bound = self.encoding.physical_bound((available + 1) as u32) as usize;
                let scan = receipt@.0@;
                &&& scan.claim.is_none() && scan.sweep.is_some()
                &&& self.free_records.missed(bound, ceil_words(bound as nat), scan.inspected)
                &&& self.free_records.completed(bound, scan.inspected, scan.sweep.unwrap())
                &&& FreeIds::scanned_in(scan.inspected, old(view)@, final(view)@)
                &&& scan.sweep.unwrap().witnessed(self.free_records.inventory_id(), bound as nat)
                &&& floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), scan.sweep.unwrap().first)
                &&& *final(owner) == *old(owner) && final(view)@ == receipt@.3@
            },
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof result borrows the proposed counter"
    )]
    pub(in crate::pool::banked_lifo) fn propose_extension<'a>(
        &'a self,
        head: &LifoHead,
        node: &NextLink,
        slot: u32,
        available: u32,
        previous: usize,
    ) -> Option<usize> {
        let following = available + 1;
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_inline_backing(self, link_ns);
            head.project_link(self, slot, link_ns);
            self.project_epoch_identity(origin.identity().index(), origin.identity());
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            if previous == FIRST_EPOCH {
                let ghost inline = head.initial_epoch.inline_publication(entered);
                assert(inline.reset == origin.reset());
            }
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked attempt;
        }
        let proposed = {
            proof_with! { Tracked(&mut *grant), Tracked(&mut *view), Tracked(records), Tracked(floor), Tracked(actor) => Tracked(attempt) }
            self.try_allocate_record(following)
        };
        proof_decl! {
            let ghost reserved = view@;
            let ghost allocation = attempt.0;
            origin.forward(self.backing_id(), entered, reserved);
            owner.point.get_timestamp_monotonic(reserved, entered);
            if previous != FIRST_EPOCH {
                source.raw.unwrap().forward(count.unwrap(), entered, reserved, 1);
            }
        }
        let Some(proposed) = proposed else {
            proof_decl! { let tracked rejected = (Ghost(allocation), None::<(CandidateLoan, RootProposal, &'a ReferenceCount)>, attempt.2, Ghost(reserved), Some(attempt.0.inspected)); }
            return {
                proof_with! { |= Tracked(rejected) }
                None
            };
        };
        proof_decl! {
            let tracked claim = attempt.0.claim.tracked_unwrap();
            let tracked loan = attempt.1.tracked_unwrap();
            self.project_record_at(proposed);
            if previous != FIRST_EPOCH {
                let units = source.snapshot().unwrap();
                units.forward(self.records@[previous as int].ref_count(), entered, view@, 1);
                if proposed == previous {
                    let tracked pinned = source.raw.tracked_borrow();
                    claim.vacancy.zero.excludes_live(count.tracked_borrow(), pinned, view@, 1);
                }
            }
            let ghost before_slot = view@;
            let ghost slot_read;
        }
        let top = {
            proof_with! { Tracked(&mut *view), Tracked(mark), Tracked(observed), Tracked(source),
            Ghost(available), Ghost(1u64), Ghost(link_ns) => Ghost(slot_read) }
            self.record_slot(head, previous)
        };
        proof_decl! {
            owner.point.get_timestamp_monotonic(view@, before_slot);
            let ghost before_link = view@;
            let ghost written;
        }
        proof_with! { Tracked(&mut *view), Tracked(&mut *owner) => Ghost(written) }
        node.store(top);
        proof_decl! {
            if previous != FIRST_EPOCH {
                let units = source.snapshot().unwrap();
                units.forward(self.records@[previous as int].ref_count(), reserved, view@, 1);
            }
            let tracked epoch_read;
        }
        let epoch = {
            proof_with! { Tracked(&mut *view), Tracked(if previous == FIRST_EPOCH { None } else { Some(source) }), Ghost(1u64) => Tracked(epoch_read) }
            self.record_epoch(previous)
        };
        proof_decl! {
            origin.forward(self.backing_id(), reserved, view@);
            if previous == FIRST_EPOCH {
                assert(origin.identity().birth.is_none());
            }
            assert(epoch == origin.identity().index());
            if epoch == FIRST_EPOCH {
                self.permanent_epoch_at(origin.identity());
            } else {
                self.project_counted_epoch(epoch, origin.identity());
                self.confirm_counted_epoch_at(*ready, origin.identity());
            }
            claim.vacancy.forward(claim.key, reserved, view@);
            owner.point.get_timestamp_monotonic(view@, before_link);
            let tracked published;
            let ghost wrote = view@;
        }
        // The candidate may be pinned speculatively, but only the winning root can pay its debt.
        proof_with! { Tracked(rise), Tracked(view), Tracked(claim.vacancy), Tracked(records), Tracked(claim.bit),
        Tracked(origin), Tracked(Some(epochs)) => Tracked(published) }
        self.write_record(proposed, slot, epoch, following, previous);
        proof_decl! {
            let tracked proposal = (published.2, published.0, published.3);
            owner.point.get_timestamp_monotonic(view@, wrote);
            if previous != FIRST_EPOCH {
                source.raw.unwrap().forward(count.unwrap(), reserved, view@, 1);
            }
            let tracked receipt = (Ghost(allocation), Some((loan, proposal, published.4)), None::<SlotActor>, Ghost(reserved), None::<Map<nat, WordObservation>>);
        }
        proof_with! { |= Tracked(receipt) }
        Some(proposed)
    }
}
