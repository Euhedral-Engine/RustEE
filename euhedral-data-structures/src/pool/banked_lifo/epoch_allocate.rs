// verus: proven
//! One bounded claim and publication of a reusable counted epoch.

#[cfg(verus_keep_ghost)]
mod proof;

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::cohort_admission::proof::verus::execution::Call;
#[cfg(verus_keep_ghost)]
use super::free_ids::{FreeIds, ceil_words};
#[cfg(verus_keep_ghost)]
use super::trusted::BankedReady;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::inventory::{WordObservation, bitmap_inventory};
#[cfg(verus_keep_ghost)]
use super::trusted::quota::stable_sample;
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{EpochGrant, TransferCounts};
#[cfg(verus_keep_ghost)]
use super::trusted::startup::{EpochAllocation, StartedEpoch};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
impl BankedLifo {
    // Keep the caller's unused direct charge across failed scans.
    #[verus_spec(id =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(charge): Tracked<epoch_charges::slots>, Ghost(waiting): Ghost<Call>,
            Tracked(grant): Tracked<EpochGrant>
            -> result: Tracked<(StartedEpoch, Ghost<ThreadView>, Ghost<Seq<(WordObservation, WordObservation)>>, Ghost<Option<TransferCounts>>)>
        requires
            self.epoch_storage_started(*ready), self.quota_layout(self.capacity()),
            grant.instance_id() == self.slot_actor_id(), grant.count() == 1,
            waiting.awaiting_epoch(*self, charge.element()),
            charge.instance_id() == self.backing_budget(),
            self.records@.len() <= charge.element() < self.epochs@.len(),
        ensures
            result@.1@.contains(old(vs)@), final(vs)@.contains(result@.1@),
            self.witnessed_epoch_start(*ready, id, result@.0, charge, result@.1@, final(vs)@),
            self.epoch_retries(result@.2@, old(vs)@, result@.1@),
            self.epoch_paid(result@.2@.len(), result@.3@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn new_epoch(&self) -> usize {
        proof_decl! {
            let ghost entered = vs@;
            let tracked mut held = charge;
            let tracked mut fee = grant;
            let ghost mut counts: Option<TransferCounts> = None;
            let tracked mut floor: Option<bitmap_inventory::samples> = None;
            let ghost mut misses: Seq<(WordObservation, WordObservation)> = Seq::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.epoch_storage_started(*ready), self.quota_layout(self.capacity()),
                waiting.awaiting_epoch(*self, charge.element()),
                fee.instance_id() == self.slot_actor_id(), fee.count() == 1,
                self.epoch_paid(misses.len(), counts),
                held == charge, charge.instance_id() == self.backing_budget(),
                self.records@.len() <= charge.element() < self.epochs@.len(),
                entered == old(vs)@, vs@.contains(entered),
                floor.is_some() == (misses.len() > 0),
                floor.is_some() ==> floor.unwrap().instance_id() == self.free_epochs.inventory_id(),
                floor.is_some() ==> floor.unwrap() == misses.last().1.snapshot,
                self.epoch_retries(misses, entered, vs@),
        ))]
        loop {
            proof_decl! {
                waiting.pending_epoch(*self, charge.element(), (misses, entered, vs@), None);
                let ghost before = vs@;
                let tracked prior = if floor.is_some() { Some(floor.tracked_borrow()) } else { None };
                let tracked attempt;
            }
            let next = {
                proof_with! { Tracked(&mut *vs), Tracked(ready), Tracked(held), Tracked(&mut fee), Tracked(prior) => Tracked(attempt) }
                self.try_allocate_epoch()
            };
            if let Some(id) = next {
                proof_decl! {
                    let tracked result = (attempt.started.tracked_unwrap(), Ghost(before), Ghost(misses), Ghost(counts));
                    waiting.pending_epoch(*self, charge.element(), (misses, entered, before), Some(result.0.revision));
                }
                return {
                    proof_with! { |= Tracked(result) }
                    id
                };
            }
            proof! {
                let tracked (reservation, revision, progress) =
                    self.resume_epoch_scan(ready, attempt, floor, before, vs@);
                self.append_epoch_miss(misses, entered, before, vs@, progress@);
                counts = Some(self.epoch_retry_bound(*ready, misses.push(progress@), entered, vs@,
                    &revision, super::trusted::create_open_invariant_credit()));
                held = reservation;
                floor = Some(revision);
                misses = misses.push(progress@);
            }
        }
    }

    #[inline]
    #[verus_spec(id =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(charge): Tracked<epoch_charges::slots>,
            Tracked(grant): Tracked<&mut EpochGrant>,
            Tracked(floor): Tracked<Option<&bitmap_inventory::samples>> -> attempt: Tracked<EpochAllocation>
        requires
            self.epoch_storage_started(*ready), self.quota_layout(self.capacity()),
            charge.instance_id() == self.backing_budget(),
            self.records@.len() <= charge.element() < self.epochs@.len(),
            old(grant).instance_id() == self.slot_actor_id(), old(grant).count() == 1,
            floor.is_some() ==> floor.unwrap().instance_id() == self.free_epochs.inventory_id(),
        ensures
            final(grant).instance_id() == self.slot_actor_id(),
            final(grant).count() == if id.is_some() { 0nat } else { 1nat },
            final(vs)@.contains(old(vs)@),
            match id {
                Some(id) => {
                    &&& attempt@.started.is_some() && attempt@.charge.is_none() && attempt@.sweep.is_none()
                    &&& self.witnessed_epoch_start(*ready, id, attempt@.started.unwrap(), charge, old(vs)@, final(vs)@)
                },
                None => {
                    let bound = self.epochs@.len() as usize;
                    &&& attempt@.started.is_none() && attempt@.charge == Some(charge)
                    &&& self.free_epochs.missed(bound, ceil_words(bound as nat), attempt@.inspected)
                    &&& attempt@.sweep.is_some() && attempt@.sweep.unwrap().later.is_some()
                    &&& FreeIds::scanned_in(attempt@.inspected, old(vs)@, final(vs)@)
                    &&& self.free_epochs.completed(bound, attempt@.inspected, attempt@.sweep.unwrap())
                    &&& attempt@.sweep.unwrap().witnessed(self.free_epochs.inventory_id(), bound as nat)
                    &&& floor.is_some() ==> FreeIds::follows_floor(*floor.unwrap(), attempt@.sweep.unwrap().first)
                    &&& floor.is_some() ==> attempt@.sweep.unwrap().first.snapshot.includes(floor.unwrap().value())
                },
            },
    )]
    pub(super) fn try_allocate_epoch(&self) -> Option<usize> {
        proof_decl! {
            self.epoch_allocation_range(*ready);
            self.epoch_catalog(*ready);
            self.free_epochs.charged_inventory((self.backing_budget(), self.epochs@.len() as int), charge);
            let tracked epochs = ready.borrow_epochs();
            let tracked fee = grant.split(1);
            let tracked scanned;
        }
        let id = {
            proof_with! { Tracked(&mut *vs), Tracked(epochs), Tracked(floor), Tracked(Some(charge)),
            Tracked((None, Some(fee), self.slot_actor_catalog().clone())), Tracked(None) => Tracked(scanned) }
            self.free_epochs.take_below(self.epochs.len())
        };
        if let Some(index) = id {
            let epoch = &self.epochs[index];
            proof_decl! {
                let ghost claimed = vs@;
                self.epoch_allocation_entry(*ready, index);
                let tracked backing = self.allocator_backing();
                let tracked bit = scanned.0.tracked_unwrap();
                let ghost selected = bit;
                let tracked number = scanned.6.tracked_unwrap();
                let tracked vacant = scanned.2.tracked_unwrap().take_epoch(epoch.key(), claimed);
                let ghost vacancy = vacant;
                let tracked published;
            }
            proof_with! { Tracked(&mut *vs), Tracked(vacant), Tracked(bit), Tracked(epochs), Tracked(number),
            Ghost(&self.free_epochs), Ghost(index), Ghost((self.link_directory(), self.capacity())),
            Tracked(backing) => Tracked(published) }
            epoch.start();
            proof_decl! {
                let tracked (lease, pending, write) = published;
                let tracked started = StartedEpoch {
                    lease, pending, revision: scanned.3.tracked_unwrap(), bit: selected, vacancy, claimed, publication: write@,
                };
                self.free_epochs.inventory().count_changes(&started.revision, &started.revision);
                let tracked attempt = EpochAllocation {
                    started: Some(started), charge: None, inspected: scanned.1, sweep: None,
                };
            }
            return {
                proof_with! { |= Tracked(attempt) }
                id
            };
        }
        proof_decl! {
            grant.join(scanned.8.tracked_unwrap().1.tracked_unwrap());
            let tracked direct = scanned.5.tracked_unwrap();
            let ghost sweep = scanned.4@.unwrap();
            if sweep.later.is_none() {
                self.project_quota_layout(self.capacity());
                let ghost bound = self.epochs@.len() as usize;
                let ghost requester = (direct.element() - self.records@.len()) as nat;
                let tracked sample = stable_sample(&self.free_epochs, bound, &scanned.1, sweep);
                self.free_epochs.missed_word(bound, ceil_words(bound as nat), scanned.1, 0);
                let ghost first = scanned.1[0nat];
                assert(first.observed() == sweep.first);
                let ghost evidence = first.charges.unwrap();
                evidence.account(first.observed(), first.physical(), direct, bound as int);
                self.epoch_prefix_has_room(&sample, requester, &direct, evidence.assignments());
                assert(false);
            }
            // A new scan may start at the preceding scan's final
            // revision. It cannot lose any of the claims already seen.
            if floor.is_some() {
                let tracked previous = floor.tracked_unwrap();
                let ghost bound = self.epochs@.len() as usize;
                self.free_epochs.missed_word(bound, ceil_words(bound as nat), scanned.1, 0);
                let tracked first = scanned.1.tracked_borrow(0);
                assert(first.observed() == sweep.first);
                self.free_epochs.inventory().checked_interval(
                    super::trusted::create_open_invariant_credit(), previous, &first.snapshot);
            }
            let tracked attempt = EpochAllocation {
                started: None, charge: Some(direct), inspected: scanned.1, sweep: Some(sweep),
            };
        }
        proof_with! { |= Tracked(attempt) }
        None
    }
}
