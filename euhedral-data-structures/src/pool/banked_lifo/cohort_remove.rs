// verus: proven
//! Preparing and recycling a conditional cohort removal.

mod attempt;
mod operation;
#[cfg(verus_keep_ghost)]
mod proof;
mod retry;
#[cfg(verus_keep_ghost)]
pub(super) use proof::{CohortEmptySample, CohortPop};

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::LifoHead;
#[cfg(verus_keep_ghost)]
use super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::free_ids::CandidateLoan;
#[cfg(verus_keep_ghost)]
use super::free_ids::{FreeIds, ceil_words};
use super::record::NO_DEBT;
#[cfg(verus_keep_ghost)]
use super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::trusted::LinkPublication;
#[cfg(verus_keep_ghost)]
use super::trusted::SlotActor;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{
    BackingPred, RecordSupport, ReleaseRight, RetiringRoot, SettledBacking, SettledRow, UnitRow,
    same_record_units,
};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{ChainEdit, publication_in};
#[cfg(verus_keep_ghost)]
use super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::RetainOrigin;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::IdRelease;
#[cfg(verus_keep_ghost)]
use super::trusted::inventory::{WordObservation, bitmap_inventory};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::SeenLink;
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::FieldWrites;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{
    RawRetainer, RecordDecrement, ReferenceUnits, carries_raw, carries_raw_join,
};
#[cfg(verus_keep_ghost)]
use super::trusted::rejected_records::{RejectedHandoff, covers_handoff};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::RootProposal;
#[cfg(verus_keep_ghost)]
use super::trusted::startup::RecordAllocation;
#[cfg(verus_keep_ghost)]
use super::trusted::{BankedReady, RawActorRight};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::Relaxed;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, load_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(next =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(head): Ghost<&LifoHead>,
            Ghost(link_ns): Ghost<int>, Ghost(publication): Ghost<LinkPublication>
            -> seen: Tracked<SeenLink>
        requires
            head.uses(self, link_ns), slot < self.capacity(),
            publication_in(self.link_directory(), slot, Some(publication)),
            publication.seen(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            slot < self.links@.len(),
            seen@.load.order == Relaxed,
            seen@.point.loc() == publication.point.loc(),
            seen@.receipt.instance_id() == publication.id,
            publication.write.at <= seen@.load.timestamp,
            load_relaxed(seen@.point, old(view)@, final(view)@, next, seen@.load.timestamp, seen@.load.message_view),
            ChainEdit::Pop(seen@, old(view)@).valid(self.link_directory(), final(view)@, slot, next, Some(publication)),
        no_unwind
    )]
    pub(super) fn root_successor(&self, slot: u32) -> u32 {
        proof_decl! {
            head.project_link(self, slot, link_ns);
            let ghost entered = view@;
            let tracked seen;
        }
        let next = {
            proof_with! { Tracked(view) => Tracked(seen) }
            self.links[slot as usize].load()
        };
        proof! { publication.point.get_timestamp_loc(seen.point, entered); }
        proof_with! { |= Tracked(seen) }
        next
    }
}

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(proposal): Tracked<RootProposal>, Tracked(loan): Tracked<CandidateLoan>
            -> receipt: Tracked<(Ghost<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
                Option<bitmap_inventory::samples>, Ghost<Option<RawRetainer>>, Option<RejectedHandoff>, SlotActor)>
        requires
            self.record_at(id), id < self.records@.len(), self.epoch_storage_started(*ready),
            self.free_records.started(ready.record_registration().0),
            self.free_records.wf(), self.record_proposals_registered(),
            self.free_records.inventory_namespace() != self.backing_namespace(),
            loan.belongs_to(self.free_records.inventory_id(), self.free_records.proposal_registry()),
            loan.occupation() == proposal.0.value().binding.occupation,
            proposal.0.value().binding.key == self.records@[id as int].key(),
            proposal.0.instance_id() == proposal.0.value().binding.key.refs.1,
            proposal.0.value().initial_references() == available as nat + 1,
            proposal.1.describes(proposal.0.value(), proposal.0.key(), self.backing_id(), available, old(view)@),
            self.epoch_at(proposal.0.value().epoch.index(), proposal.0.value().epoch),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.0@.0.subject == ((proposal.0.instance_id(), proposal.0.key()), proposal.0.value()),
            receipt@.0@.0.witnessed(self.records@[id as int].ref_count(), (available as u64 + 1) as u64, old(view)@),
            final(view)@.contains(receipt@.0@.0.view),
            receipt@.0@.1.is_some() == (receipt@.0@.0.before == available as u64 + 1),
            receipt@.1.is_some() == receipt@.0@.1.is_some(),
            receipt@.2@.is_some() == receipt@.1.is_none(),
            receipt@.3.is_some() == receipt@.2@.is_some(),
            receipt@.4 == loan.actor(),
            receipt@.2@.is_some() ==> {
                let dec = receipt@.0@.0;
                let retained = receipt@.2@.unwrap();
                &&& retained.witnessed(dec, (self.slot_actor_id(), self.capacity()), (available + 1) as u64)
                &&& covers_handoff(receipt@.3.unwrap(), self.backing_id(), dec, retained)
            },
            if receipt@.0@.1.is_some() {
                let (bit, returned) = receipt@.0@.1.unwrap();
                &&& returned.contains(receipt@.0@.0.view)
                &&& bit.occupation == proposal.0.value().binding.occupation
                &&& self.free_records.released_at_revision(id, bit, receipt@.1.unwrap(), returned, final(view)@)
            } else { final(view)@ == receipt@.0@.0.view },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the decrement and vacancy receipts to the unit return"
    )]
    pub(super) fn release_proposed_record(&self, id: usize, available: u32) {
        proof_decl! {
            self.project_record_at(id);
            self.epoch_allocation_range(*ready);
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked backing = self.allocator_backing();
            let tracked credit = create_open_invariant_credit();
            let tracked retired;
        }
        proof! {
            open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                BackingPred::opened(backing.constant(), &registered);
                retired = proposal.1.retire(&mut registered, proposal.0.value(), proposal.0.key(),
                    self.backing_id(), available, view@);
            });
        }
        let amount = available as u64 + 1;
        proof_decl! { let tracked released; }
        proof_with! {
            Tracked(&mut *view), Tracked(Some(retired.0)), Tracked(records), Tracked(epochs), Ghost(None), Tracked(Some(retired.1)), Tracked(None), Tracked(None), Tracked(None) => Tracked(released)
        }
        self.release_record(id, amount);
        proof_decl! {
            let tracked inventory = self.free_records.inventory();
            let tracked backing_credit = create_open_invariant_credit();
            let tracked inventory_credit = create_open_invariant_credit();
            let tracked actor;
        }
        proof! {
            open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
                BackingPred::opened(backing.constant(), &registered);
                actor = if released.0@.1.is_some() {
                    let (bit, entered) = released.0@.1.unwrap();
                    loan.retired(inventory, inventory_credit, &mut registered, &self.free_records, id, bit,
                        released.2.tracked_borrow(), entered, view@)
                } else {
                    loan.transferred(inventory, inventory_credit, &mut registered, released.4.tracked_borrow(),
                        self.backing_id(), released.0@.0.unwrap(), released.3@.unwrap())
                };
            });
        }
        proof_decl! {
            let tracked receipt = (Ghost((released.0@.0.unwrap(), released.0@.1)), released.2, released.3, released.4, actor);
        }
        proof_with! { |= Tracked(receipt) }
        ()
    }
}

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(id =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(origin): Tracked<&RetainOrigin>, Ghost(head): Ghost<&LifoHead>,
            Ghost(link_ns): Ghost<int>, Ghost(tip): Ghost<LinkPublication>, Ghost(previous): Ghost<usize>,
            Tracked(source): Tracked<Option<(&ReferenceCount, &RecordSupport)>>, Tracked(actor): Tracked<SlotActor>,
            Tracked(floor): Tracked<Option<&bitmap_inventory::samples>>
            -> receipt: Tracked<(SeenLink, Option<RootProposal>,
                Ghost<(u32, ThreadView, ThreadView, RecordAllocation, Option<FieldWrites>)>,
                Option<Map<nat, WordObservation>>, Option<CandidateLoan>, Option<SlotActor>, Option<&'a ReferenceCount>)>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            old(grant).instance_id() == self.slot_actor_id(), old(grant).count() == 1,
            head.uses(self, link_ns), self.record_allocation_shape(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            self.free_records.inventory_namespace() != self.backing_namespace(),
            available <= self.encoding.capacity(),
            floor.is_some() ==> self.encoding.physical_bound(available) > 0
                && floor.unwrap().instance_id() == self.free_records.inventory_id(),
            actor.instance_id() == self.slot_actor_id(), CandidateLoan::accepts(actor),
            top < self.capacity(), publication_in(self.link_directory(), top, Some(tip)), tip.seen(old(view)@),
            self.epoch_at(epoch, origin.identity()), origin.seen(self.backing_id(), old(view)@),
            epoch != FIRST_EPOCH ==> epoch < self.epochs@.len(),
            source.is_some() == (previous != FIRST_EPOCH),
            source.is_some() ==> {
                let (count, support) = source.unwrap();
                &&& self.record_at(previous) && previous < self.records@.len()
                &&& count == self.records@[previous as int].ref_count()
                &&& support.for_registry(self.backing_id()) && support.snapshot().is_some()
                &&& support.snapshot().unwrap().acquired(count, old(view)@, 1)
                &&& support.snapshot().unwrap().publication.value().binding.matches(&self.free_records, previous)
            },
            origin.record_namespace().is_some() ==> {
                &&& epoch != FIRST_EPOCH
                &&& origin.record_namespace().unwrap() != self.backing_namespace()
                &&& origin.record_namespace().unwrap() != self.epochs@[epoch as int].ref_count().namespace()
                &&& origin.record_namespace().unwrap() != self.free_epochs.inventory_namespace()
            },
        ensures
            final(grant).instance_id() == self.slot_actor_id(),
            final(grant).count() == if id.is_none() { 1nat } else { 0nat },
            final(view)@.contains(old(view)@), origin.seen(self.backing_id(), final(view)@),
            id.is_some() == receipt@.1.is_some(),
            id.is_some() == receipt@.2@.4.is_some(),
            receipt@.3.is_some() == id.is_none(),
            receipt@.4.is_some() == id.is_some(),
            receipt@.6.is_some() == id.is_some(),
            receipt@.5 == if id.is_none() { Some(actor) } else { None },
            id.is_none() ==> receipt@.3.unwrap() == receipt@.2@.3.inspected,
            {
                let (next, sampled, allocated, reservation, writes) = receipt@.2@;
                let bound = self.encoding.physical_bound(available) as usize;
                &&& sampled.contains(old(view)@) && allocated.contains(sampled) && final(view)@.contains(allocated)
                &&& ChainEdit::Pop(receipt@.0, old(view)@).valid(self.link_directory(), final(view)@, top, next, Some(tip))
                &&& receipt@.0.load.order == Relaxed
                &&& load_relaxed(receipt@.0.point, old(view)@, sampled, next,
                    receipt@.0.load.timestamp, receipt@.0.load.message_view)
                &&& if id.is_some() {
                    let record = self.records@[id.unwrap() as int];
                    let (candidate, budget, draft) = receipt@.1.unwrap();
                    let fields = candidate.value().fields;
                    &&& receipt@.4.unwrap().issued(actor, reservation.claim.unwrap().bit, reservation.claim.unwrap().revision)
                    &&& receipt@.4.unwrap().belongs_to(self.free_records.inventory_id(), self.free_records.proposal_registry())
                    &&& id.unwrap() != previous
                    &&& reservation.claim.is_some() && reservation.sweep.is_none()
                    &&& self.witnessed_record_claim(id.unwrap(), bound, reservation.claim.unwrap(), sampled, allocated)
                    &&& candidate.value().binding.key == record.key()
                    &&& candidate.value().initial_references() == available as nat + 1
                    &&& candidate.value().binding.matches(&self.free_records, id.unwrap())
                    &&& candidate.value().binding.occupation == reservation.claim.unwrap().bit.occupation_id()
                    &&& receipt@.6 == Some(record.ref_count())
                    &&& candidate.instance_id() == record.ref_count().id()
                    &&& candidate.instance_id() == candidate.value().binding.key.refs.1
                    &&& candidate.value().epoch == origin.identity() && candidate.value().epoch_reset == origin.reset()
                    &&& self.epoch_at(candidate.value().epoch.index(), candidate.value().epoch)
                    &&& candidate.value().view == final(view)@
                    &&& match *origin {
                        RetainOrigin::Record(source, _, _) => id.unwrap() != source.key().index,
                        RetainOrigin::Lifetime(_) => true,
                    }
                    &&& budget.describes(candidate.value(), candidate.key(), self.backing_id(), available, final(view)@)
                    &&& draft.instance_id() == candidate.instance_id() && draft.key() == candidate.key()
                    &&& draft.paired() && draft.value() == candidate.value()
                    &&& writes.unwrap().current(fields)
                    &&& writes.unwrap().published(&record, allocated, final(view)@, next, available, epoch, NO_DEBT)
                } else {
                    &&& reservation.claim.is_none() && reservation.sweep.is_some()
                    &&& self.free_records.missed(bound, ceil_words(bound as nat), reservation.inspected)
                    &&& reservation.inspected.dom() == Set::<nat>::range(0, ceil_words(bound as nat))
                    &&& self.free_records.completed(bound, reservation.inspected, reservation.sweep.unwrap())
                    &&& FreeIds::scanned_in(reservation.inspected, sampled, allocated)
                    &&& reservation.sweep.unwrap().witnessed(self.free_records.inventory_id(), bound as nat)
                    &&& floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), reservation.sweep.unwrap().first)
                    &&& final(view)@ == allocated
                }
            },
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof result borrows the proposed counter"
    )]
    pub(super) fn propose_removal<'a>(
        &'a self,
        top: u32,
        available: u32,
        epoch: usize,
    ) -> Option<usize> {
        proof_decl! {
            head.project_cohort(self, link_ns);
            self.project_epoch_identity(epoch, origin.identity());
            assert(self.capacity() == self.encoding.capacity());
            let ghost entered = view@;
            let tracked seen;
        }
        let next = {
            proof_with! { Tracked(&mut *view), Ghost(head), Ghost(link_ns), Ghost(tip) => Tracked(seen) }
            self.root_successor(top)
        };
        proof_decl! {
            let ghost sampled = view@;
            let tracked records = ready.borrow_records();
            let tracked attempt;
        }
        let id = {
            proof_with! { Tracked(&mut *grant), Tracked(&mut *view), Tracked(records), Tracked(floor), Tracked(actor) => Tracked(attempt) }
            self.try_allocate_record(available)
        };
        proof_decl! {
            let ghost allocated = view@;
            let ghost reservation = attempt.0;
            origin.forward(self.backing_id(), entered, allocated);
        }
        let Some(proposed) = id else {
            return {
                proof_decl! { let tracked outcome = (
                    seen, None::<RootProposal>,
                    Ghost((next, sampled, allocated, reservation, None::<FieldWrites>)),
                    Some(attempt.0.inspected), None, attempt.2, None::<&'a ReferenceCount>,
                ); }
                proof_with! { |= Tracked(outcome) }
                None
            };
        };
        proof_decl! {
            let tracked mut claim = attempt.0.claim.tracked_unwrap();
            self.epoch_allocation_range(*ready);
            self.project_record_at(proposed);
            let tracked backing = self.allocator_backing();
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            if source.is_some() {
                self.project_record_at(previous);
                let tracked (count, support) = source.tracked_unwrap();
                support.snapshot().unwrap().forward(count, entered, allocated, 1);
                count.distinct_reservation(&self.free_records, proposed, &mut claim.bit,
                    support, allocated, 1, backing, backing_credit, record_credit);
            }
            if epoch != FIRST_EPOCH {
                self.project_counted_epoch(epoch, origin.identity());
                self.confirm_counted_epoch_at(*ready, origin.identity());
            }
            let tracked epochs = ready.borrow_epochs();
            let tracked published;
        }
        proof_with! { Tracked(rise), Tracked(view), Tracked(claim.vacancy), Tracked(records), Tracked(claim.bit), Tracked(origin), Tracked(Some(epochs)) => Tracked(published) }
        self.write_record(proposed, next, epoch, available, NO_DEBT);
        proof_decl! {
            let tracked outcome = (seen, Some((published.2, published.0, published.3)),
                Ghost((next, sampled, allocated, reservation, Some(published.1@.0))), None, attempt.1, None, Some(published.4));
        }
        proof_with! { |= Tracked(outcome) }
        Some(proposed)
    }
}

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(retired): Tracked<Option<ReferenceUnits>>, Tracked(operation): Tracked<Option<ReferenceUnits>>,
            Ghost(actor): Ghost<Option<nat>>, Tracked(right): Tracked<Option<ReleaseRight>>, Tracked(sponsor): Tracked<RetiringRoot>
            -> receipt: Tracked<(Ghost<(Option<RecordDecrement>, Option<(IdRelease, ThreadView)>)>, Option<RawActorRight>, Option<SettledBacking>, SlotActor)>
        requires
            sponsor.protects(self.backing_id(), retired, available as nat + 1),
            right.is_some() ==> {
                &&& right.unwrap().instance_id() == self.backing_id()
                &&& right.unwrap().value().is_some() ==> {
                    &&& actor.is_none() && retired.is_some() && operation == right.unwrap().value()
                    &&& same_record_units(right.unwrap().value().unwrap(), retired.unwrap())
                }
            },
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            retired.is_some() == (id != FIRST_EPOCH), operation.is_some() == retired.is_some(),
            actor.is_some() ==> operation.is_some(),
            retired.is_some() ==> {
                let root = retired.unwrap();
                let pin = operation.unwrap();
                let count = self.records@[id as int].ref_count();
                &&& self.record_at(id)
                &&& root.acquired(count, old(view)@, (available as u64 + 1) as u64) && root.ordinary()
                &&& pin.acquired(count, old(view)@, 1) && carries_raw(pin.token.multiset(), actor)
                &&& root.birth == pin.birth
                &&& root.publication.instance_id() == pin.publication.instance_id()
                &&& root.publication.value() == pin.publication.value()
                &&& self.epoch_at(root.publication.value().epoch.index(), root.publication.value().epoch)
            },
        ensures
            receipt@.3 == sponsor.actor(),
            final(view)@.contains(old(view)@),
            receipt@.0@.0.is_some() == retired.is_some(),
            receipt@.2.is_some() == right.is_some(),
            receipt@.2.is_some() ==> {
                &&& receipt@.2.unwrap().instance_id() == self.backing_id()
                &&& receipt@.2.unwrap().element() == right.unwrap().key()
            },
            receipt@.1.is_some() == actor.is_some(),
            receipt@.1.is_some() ==> {
                let right = receipt@.1.unwrap();
                &&& right.instance_id() == self.slot_actor_id() && right.key() == actor.unwrap()
                &&& right.value().is_none()
            },
            if retired.is_some() {
                let root = retired.unwrap();
                let dec = receipt@.0@.0.unwrap();
                &&& dec.subject == ((root.publication.instance_id(), root.birth), root.publication.value())
                &&& dec.witnessed(self.records@[id as int].ref_count(), (available as u64 + 2) as u64, old(view)@)
                &&& final(view)@.contains(dec.view)
                &&& receipt@.0@.1.is_some() == (dec.before == available as u64 + 2)
                &&& if receipt@.0@.1.is_some() {
                    let (bit, returned) = receipt@.0@.1.unwrap();
                    &&& returned.contains(dec.view)
                    &&& bit.occupation == root.publication.value().binding.occupation
                    &&& self.free_records.released(id, bit, returned, final(view)@)
                } else { final(view)@ == dec.view }
            } else { receipt@.0@.1.is_none() && final(view)@ == old(view)@ },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the decrement and returned actor right to the unit return"
    )]
    pub(super) fn release_removed_record(&self, id: usize, available: u32) {
        proof_decl! {
            self.epoch_allocation_range(*ready);
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked remaining = if retired.is_some() {
                self.project_record_at(id);
                let count = self.records@[id as int].ref_count();
                let tracked mut root = retired.tracked_unwrap();
                let tracked pin = operation.tracked_unwrap();
                let ghost ordinary = root.token.multiset();
                let ghost pinned = pin.token.multiset();
                if actor.is_some() {
                    carries_raw_join(ordinary, pinned, actor.unwrap());
                }
                let ghost original = root;
                root.join(pin, count, view@, (available as u64 + 1) as u64, 1);
                sponsor.joined(self.backing_id(), original, root, available as nat + 1);
                Some(root)
            } else { None };
            let ghost completed = right;
            let tracked row = UnitRow::completed(right);
            let tracked released;
        }
        let refs = available as u64 + 2;
        proof_with! { Tracked(view), Tracked(remaining), Tracked(records), Tracked(epochs), Ghost(actor), Tracked(None), Tracked(None), Tracked(row), Tracked(Some((sponsor, Ghost(available as nat + 1)))) => Tracked(released) }
        self.release_record(id, refs);
        proof_decl! { let tracked returned = (released.0, released.1, SettledRow::into_completed(released.7, completed), released.8.tracked_unwrap()); }
        proof_with! { |= Tracked(returned) }
        ()
    }
}
