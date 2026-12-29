// verus: proven
//! Bounded reservations in the record bitmap.

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::free_ids::CandidateLoan;
#[cfg(verus_keep_ghost)]
use super::free_ids::FreeIds;
#[cfg(verus_keep_ghost)]
use super::free_ids::{ceil_words, prefix_mask, prefix_mask_bits};
#[cfg(verus_keep_ghost)]
use super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::trusted::SlotActor;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::has_bit;
#[cfg(verus_keep_ghost)]
use super::trusted::inventory::bitmap_inventory;
#[cfg(verus_keep_ghost)]
use super::trusted::startup::{RecordAllocation, RecordClaim};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {

impl BankedLifo {
    pub(super) open spec fn witnessed_record_claim(
        &self, id: usize, bound: usize, claim: RecordClaim, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let snapshot = claim.revision.value();
        &&& id < bound
        &&& self.record_at(id)
        &&& self.free_records.keys().dom().contains(id as nat)
        &&& claim.key == self.free_records.keys()[id as nat]
        &&& claim.key == self.records@[id as int].key()
        &&& claim.key.budget == (self.backing_budget(), self.epochs@.len() as int)
        &&& !claim.key.is_epoch && claim.key.index == id && claim.key.registry == self.free_records.start_id()
        &&& self.free_records.owns(id, claim.bit)
        &&& claim.bit.occupation_id().birth == snapshot.revision
        &&& snapshot.changed_birth == Some(claim.bit.occupation_id().birth)
        &&& returned.contains(claim.bit.release_view)
        &&& claim.vacancy.ready_at(claim.key, returned)
        &&& claim.revision.instance_id() == self.free_records.inventory_id()
        &&& snapshot.valid() && snapshot.counted() && claim.revision.key() == snapshot.revision
        &&& snapshot.occupied.contains(id as nat) && snapshot.change.is_some()
        &&& {
            let change = snapshot.change.unwrap();
            &&& change.index() == id
            &&& change.word == id / 64 && change.bit == claim.bit.bit()
            &&& change.before.loc() == self.free_records.word_at(id).unwrap().0
            &&& change.word < ceil_words(bound as nat)
            &&& has_bit(prefix_mask(bound as nat, change.word), change.bit)
            &&& !change.available && change.acquired(claim.bit, invoked, returned)
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(id =>
        with Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
            Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(floor): Tracked<Option<&bitmap_inventory::samples>>, Tracked(actor): Tracked<SlotActor>
            -> attempt: Tracked<(RecordAllocation, Option<CandidateLoan>, Option<SlotActor>)>
        requires
            old(grant).instance_id() == self.slot_actor_id(), old(grant).count() == 1,
            self.record_allocation_shape(), self.free_records.started(*ready),
            self.free_records.inventory_namespace() != self.backing_namespace(),
            available <= self.encoding.capacity(),
            actor.instance_id() == self.slot_actor_id(), CandidateLoan::accepts(actor),
            floor.is_some() ==> self.encoding.physical_bound(available) > 0
                && floor.unwrap().instance_id() == self.free_records.inventory_id(),
        ensures
            final(grant).instance_id() == self.slot_actor_id(),
            final(grant).count() == if id.is_none() { 1nat } else { 0nat },
            final(vs)@.contains(old(vs)@),
            {
                let bound = self.encoding.physical_bound(available) as usize;
                match id {
                    Some(id) => {
                        &&& attempt@.0.claim.is_some() && attempt@.0.sweep.is_none()
                        &&& attempt@.1.is_some() && attempt@.2.is_none()
                        &&& attempt@.1.unwrap().issued(actor, attempt@.0.claim.unwrap().bit, attempt@.0.claim.unwrap().revision)
                        &&& attempt@.1.unwrap().belongs_to(self.free_records.inventory_id(), self.free_records.proposal_registry())
                        &&& self.witnessed_record_claim(id, bound, attempt@.0.claim.unwrap(), old(vs)@, final(vs)@)
                    },
                    None => {
                        &&& attempt@.0.claim.is_none() && attempt@.0.sweep.is_some()
                        &&& attempt@.1.is_none() && attempt@.2 == Some(actor)
                        &&& self.free_records.missed(bound, ceil_words(bound as nat), attempt@.0.inspected)
                        &&& attempt@.0.inspected.dom() == Set::<nat>::range(0, ceil_words(bound as nat))
                        &&& self.free_records.completed(bound, attempt@.0.inspected, attempt@.0.sweep.unwrap())
                        &&& FreeIds::scanned_in(attempt@.0.inspected, old(vs)@, final(vs)@)
                        &&& attempt@.0.sweep.unwrap().witnessed(self.free_records.inventory_id(), bound as nat)
                        &&& floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), attempt@.0.sweep.unwrap().first)
                    },
                }
            },
    )]
    pub(super) fn try_allocate_record(&self, available: u32) -> Option<usize> {
        let bound = self.encoding.bound(available);
        proof_decl! {
            self.free_records.ordinary_inventory();
            let tracked backing = self.allocator_backing();
            let tracked fee = grant.split(1);
            let tracked scan;
        }
        let id = {
            proof_with! { Tracked(&mut *vs), Tracked(ready), Tracked(floor), Tracked(None), Tracked((Some((actor, fee)), None, self.slot_actor_catalog().clone())), Tracked(Some(backing)) => Tracked(scan) }
            self.free_records.take_below(bound)
        };
        proof_decl! {
            let tracked attempt = if let Some(index) = id {
                self.project_record_at(index);
                let ghost key = self.free_records.keys()[index as nat];
                let tracked bit = scan.0.tracked_unwrap();
                let tracked vacancy = scan.2.tracked_unwrap().take_record(key, vs@);
                let tracked revision = scan.3.tracked_unwrap();
                self.free_records.inventory().count_changes(&revision, &revision);
                let ghost change = revision.value().change.unwrap();
                assert(change.word == index / 64 && change.bit == bit.bit());
                assert(change.word < ceil_words(bound as nat)) by (nonlinear_arith)
                    requires 64 * change.word + change.bit < bound, bound <= 64 * ceil_words(bound as nat);
                prefix_mask_bits(bound as nat, change.word, change.bit);
                let tracked allocation = RecordAllocation {
                    claim: Some(RecordClaim { key, bit, vacancy, revision }), inspected: scan.1, sweep: None,
                };
                (allocation, scan.7, None)
            } else {
                self.free_records.missed_domain(bound, ceil_words(bound as nat), scan.1);
                let tracked (actor, returned) = scan.8.tracked_unwrap().0.tracked_unwrap();
                grant.join(returned);
                (RecordAllocation { claim: None, inspected: scan.1, sweep: scan.4@ }, scan.7, Some(actor))
            };
        }
        proof_with! { |= Tracked(attempt) }
        id
    }
}
