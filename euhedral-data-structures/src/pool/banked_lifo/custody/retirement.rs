// verus: proven
//! Releasing a cohort record and returning the physical occupation at zero.

use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::references::PredecessorPayment;
#[cfg(verus_keep_ghost)]
use super::super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{BackingPred, CountDebit, RetiringRoot, SettledRow, UnitRow};
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::debt_calls::DebtPayment;
#[cfg(verus_keep_ghost)]
use super::super::trusted::id_model::IdRelease;
#[cfg(verus_keep_ghost)]
use super::super::trusted::inventory::bitmap_inventory;
#[cfg(verus_keep_ghost)]
use super::super::trusted::record_fields::EpochRead;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::{EscrowRight, RawRetainer};
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::{RecordDecrement, ReferenceUnits};
#[cfg(verus_keep_ghost)]
use super::super::trusted::rejected_records::{
    RejectedHandoff, RejectedRetirement, covers_handoff,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{RawActorRight, SlotActor};
use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::{DebtPaymentDone, DebtReleaseSeal, RootRetirement};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool::banked_lifo) open spec fn release_units(held: Option<ReferenceUnits>, payment: Option<PredecessorPayment>) -> Option<ReferenceUnits> {
    if payment.is_some() { Some(payment.unwrap().snapshot()) } else { held }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<Option<ReferenceUnits>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>, Ghost(actor): Ghost<Option<nat>>,
            Tracked(unspent): Tracked<Option<EscrowRight>>, Tracked(payment): Tracked<Option<PredecessorPayment>>,
            Tracked(row): Tracked<Option<UnitRow>>, Tracked(retiring): Tracked<Option<(RetiringRoot, Ghost<nat>)>>
            -> outcome: Tracked<(Ghost<(Option<RecordDecrement>, Option<(IdRelease, ThreadView)>)>,
                Option<RawActorRight>, Option<bitmap_inventory::samples>, Ghost<Option<RawRetainer>>, Option<RejectedHandoff>, Ghost<Option<RejectedRetirement>>, Option<(DebtPayment, DebtReleaseSeal)>,
                Option<SettledRow>, Option<SlotActor>)>
        requires
            retiring.is_some() ==> {
                let (hold, amount) = retiring.unwrap();
                &&& unspent.is_none() && payment.is_none()
                &&& hold.protects(self.backing_id(), held, amount@)
                &&& 0 < amount@ <= refs <= amount@ + 1
                &&& actor.is_some() ==> amount@ < refs
                &&& row.is_some() && row.unwrap().unit().is_some()
                    ==> amount@ + row.unwrap().unit().unwrap().token.multiset().len() <= refs
            },
            // The row of the released unit, completed or departing, settles inside this release: a row with no record
            // holds no unit, so it is inert and settles at once; otherwise a decrement that leaves
            // units settles at the decrement, and the final one after the slot is returned.
            row.is_some() ==> {
                &&& row.unwrap().registry() == self.backing_id() && row.unwrap().well_formed()
                &&& row.unwrap().unit().is_some() ==> {
                    &&& held.is_some() && payment.is_none() && actor.is_none()
                    &&& row.unwrap().included_in(held.unwrap())
                }
            },
            release_units(held, payment).is_some() == (id != FIRST_EPOCH),
            actor.is_some() ==> held.is_some(),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
            payment.is_some() ==> {
                &&& held.is_none() && actor.is_none() && unspent.is_none()
                &&& payment.unwrap().instance_id() == self.debt_id() && payment.unwrap().owns_original()
            },
            unspent.is_some() ==> {
                &&& held.is_some() && actor.is_none()
                &&& {
                    let units = held.unwrap();
                    &&& unspent.unwrap().instance_id() == units.publication.instance_id() && unspent.unwrap().key() == units.birth
                    &&& units.publication.value().initial_references() == refs
                }
            },
            release_units(held, payment).is_some() ==> {
                let units = release_units(held, payment).unwrap();
                &&& self.record_at(id)
                &&& units.acquired(self.records@[id as int].ref_count(), old(vs)@, refs)
                &&& carries_raw(units.token.multiset(), actor)
                &&& self.epoch_at(units.publication.value().epoch.index(), units.publication.value().epoch)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            outcome@.8.is_some() == retiring.is_some(),
            retiring.is_some() ==> outcome@.8.unwrap() == retiring.unwrap().0.actor(),
            outcome@.7.is_some() == row.is_some(),
            row.is_some() ==> outcome@.7.unwrap().settles(row.unwrap()),
            outcome@.1.is_some() == actor.is_some(),
            outcome@.6.is_some() == payment.is_some(),
            outcome@.6.is_some() ==> {
                &&& payment.is_some()
                &&& outcome@.0@.0.is_some()
                &&& {
                    let (paying, seal) = outcome@.6.unwrap();
                    &&& paying.instance_id() == payment.unwrap().instance_id()
                    &&& paying.key() == payment.unwrap().key() && paying.value().units == payment.unwrap().snapshot()
                    &&& paying.value().actor == payment.unwrap().actor()
                    &&& seal.instance_id() == paying.instance_id() && seal.charged(self.backing_id())
                    &&& seal.bitmap_sample().is_some() == outcome@.0@.0.unwrap().zero.is_some()
                    &&& seal.bitmap_sample() == outcome@.2
                    &&& seal.bitmap_sample() == seal.done().bitmap_receipt()
                    &&& seal.done().witnessed(self, paying.key(), payment.unwrap().snapshot(), old(vs)@,
                        outcome@.0@.0.unwrap(), outcome@.0@.1, final(vs)@)
                    &&& seal.done().key() == paying.key() && seal.done().units() == paying.value().units
                    &&& seal.done().actor() == paying.value().actor
                }
            },
            outcome@.1.is_some() ==> {
                let permit = outcome@.1.unwrap();
                permit.instance_id() == self.slot_actor_id()
                    && permit.key() == actor.unwrap() && permit.value().is_none()
            },
            outcome@.0@.0.is_some() == release_units(held, payment).is_some(),
            outcome@.2.is_some() == outcome@.0@.1.is_some(),
            outcome@.5@.is_some() == (outcome@.0@.0.is_some() && outcome@.0@.0.unwrap().retiring_actor().is_some()),
            outcome@.5@.is_some() ==> {
                let dec = outcome@.0@.0.unwrap();
                let attribution = outcome@.5@.unwrap();
                &&& dec.retiring_actor() == actor && actor.is_some() && outcome@.0@.1.is_some()
                &&& attribution.instance_id() == self.backing_id()
                &&& attribution.key() == dec.subject.0
                &&& attribution.value() == (outcome@.0@.1.unwrap().0.occupation, actor.unwrap())
            },
            outcome@.3@.is_some() == (unspent.is_some() && outcome@.0@.0.unwrap().before > refs),
            outcome@.4.is_some() == outcome@.3@.is_some(),
            outcome@.3@.is_some() ==> {
                let dec = outcome@.0@.0.unwrap();
                let retained = outcome@.3@.unwrap();
                &&& retained.witnessed(dec, (self.slot_actor_id(), self.capacity()), refs)
                &&& covers_handoff(outcome@.4.unwrap(), self.backing_id(), dec, retained)
            },
            if outcome@.0@.0.is_some() {
                let dec = outcome@.0@.0.unwrap();
                &&& dec.witnessed(self.records@[id as int].ref_count(), refs, old(vs)@)
                &&& {
                    let units = release_units(held, payment).unwrap();
                    dec.subject == ((units.publication.instance_id(), units.birth), units.publication.value())
                }
                &&& outcome@.0@.1.is_some() == (dec.before == refs)
                &&& if outcome@.0@.1.is_some() {
                    let (returned, entered) = outcome@.0@.1.unwrap();
                    &&& entered.contains(dec.view)
                    &&& self.free_records.released_at_revision(id, returned, outcome@.2.unwrap(), entered, final(vs)@)
                    &&& returned.occupation == release_units(held, payment).unwrap().publication.value().binding.occupation
                } else { final(vs)@ == dec.view }
            } else { outcome@.0@.1.is_none() && final(vs)@ == old(vs)@ },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches record release evidence to the unit return"
    )]
    pub(in crate::pool::banked_lifo) fn release_record(&self, id: usize, refs: u64) {
        proof_decl! {
            let ghost entered_release = vs@;
            let tracked (inert, counted) = if row.is_some() && row.unwrap().unit().is_none() { (row, None) } else { (None, row) };
            let tracked settled = if inert.is_some() {
                let tracked credit = create_open_invariant_credit();
                let tracked backing = self.backing.borrow();
                let tracked right = inert.tracked_unwrap().release.tracked_unwrap();
                let tracked settled;
                open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    let tracked done = BackingPred::settle_inert(&mut registered, right);
                    settled = SettledRow { settled: Some(done), direct: None };
                });
                Some(settled)
            } else { None };
        }
        if id == FIRST_EPOCH {
            proof_decl! {
                let tracked restored = if retiring.is_some() {
                    let tracked (hold, amount) = retiring.tracked_unwrap();
                    Some(hold.into_idle(self.backing_id(), amount@))
                } else { None };
            }
            return {
                proof_with! { |= Tracked((Ghost((None, None)), None, None, Ghost(None), None, Ghost(None), None, settled, restored)) }
                ()
            };
        }
        let record = &self.records[id];
        proof_decl! {
            self.project_record_at(id);
            let ghost units = release_units(held, payment).unwrap();
            let tracked catalog = if actor.is_some() { Some(self.slot_actor_catalog()) } else { None };
            let ghost subject = ((units.publication.instance_id(), units.birth), units.publication.value());
            let tracked member = if counted.is_some() { Some(counted.tracked_borrow()) } else { None };
            let tracked released;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(held), Tracked(self.backing.borrow()), Tracked(catalog), Ghost(actor), Tracked(unspent), Tracked(payment), Tracked(member) => Tracked(released) }
            record.count().release(refs)
        };
        debug_assert!(before >= refs);
        proof_decl! {
            let ghost (prior, after, event) = released.1@;
            let ghost zero = if released.0.is_some() { Some(released.0.unwrap().0.receipt) } else { None };
            let ghost decrement = RecordDecrement { subject, zero, before, prior, after, event, view: vs@ };
        }
        if before == refs {
            proof_decl! { let tracked (zero, mut slot) = released.0.tracked_unwrap(); let ghost seen; }
            let epoch = {
                proof_with! { Tracked(&mut *vs), Tracked(EpochRead::Retired(&slot, &zero)), Ghost(refs) => Ghost(seen) }
                record.epoch()
            } as usize;
            proof_decl! {
                slot.forward_epoch(decrement.view, vs@);
                let tracked lifetime = slot.take_epoch(&zero, vs@);
                let tracked retired;
                let tracked returned;
            }
            proof_with! { Tracked(&mut *vs), Tracked(lifetime), Tracked(epochs) => Tracked(retired) }
            self.release_epoch(epoch);
            proof_decl! {
                let ghost entered = vs@;
                slot.fields().forward(decrement.view, entered);
                zero.forward(record.key().refs, decrement.view, entered);
            }
            proof_with! { Tracked(vs), Tracked(zero), Tracked(slot), Tracked(records), Tracked(retired), Tracked(self.backing.borrow()) => Tracked(returned) }
            record.return_slot(&self.free_records, id);
            proof_decl! {
                let tracked ready_right = if returned.3.is_some() {
                    returned.3
                } else if released.2.is_some() {
                    let tracked credit = create_open_invariant_credit();
                    let tracked backing = self.backing.borrow();
                    let tracked clean = released.6.tracked_unwrap();
                    let tracked right = released.2.tracked_unwrap();
                    let tracked finished;
                    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        finished = BackingPred::finish_clean_lane(&mut registered, right, &clean, &returned.1);
                    });
                    Some(finished)
                } else { None };
                let ghost returned_at = Some((returned.0@, entered));
                let tracked debt_release = if released.5.is_some() {
                    let tracked count = released.5.tracked_unwrap();
                    let tracked sample = Some(returned.1.clone());
                    Some(DebtReleaseSeal::from_release(self, count, returned_at, sample, vs@, None))
                } else { None };
                let tracked settled = if counted.is_some() {
                    let tracked credit = create_open_invariant_credit();
                    let tracked backing = self.backing.borrow();
                    let tracked row = counted.tracked_unwrap();
                    row.unit().unwrap().project_occupation();
                    let tracked count = released.7.tracked_unwrap();
                    let tracked done;
                    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        done = BackingPred::settle_returned(&mut registered, row, count, &returned.1);
                    });
                    Some(done)
                } else { settled };
                let tracked restored = RootRetirement::finish(self, self.backing.borrow(), create_open_invariant_credit(), retiring,
                    Some(returned.1.clone()), None, units, decrement, refs, entered_release, id);
                let tracked result = (Ghost((Some(decrement), returned_at)), ready_right,
                    Some(returned.1), released.3, released.4, returned.2, debt_release, settled, restored);
            }
            return {
                proof_with! { |= Tracked(result) }
                ()
            };
        }
        proof_decl! {
            let tracked debt_release = if released.5.is_some() {
                let tracked count = released.5.tracked_unwrap();
                Some(DebtReleaseSeal::from_release(self, count, None, None, vs@, Some(released.8.tracked_borrow().clone())))
            } else { None };
            let tracked settled = if counted.is_some() {
                let tracked credit = create_open_invariant_credit();
                let tracked backing = self.backing.borrow();
                let tracked row = counted.tracked_unwrap();
                let tracked count = released.7.tracked_unwrap();
                let tracked done;
                open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    CountDebit::expose_member(row.key(), row.unit().unwrap());
                    done = BackingPred::settle_decremented(&mut registered, row, count, released.8.tracked_borrow());
                });
                Some(done)
            } else { settled };
            let tracked restored = RootRetirement::finish(self, self.backing.borrow(), create_open_invariant_credit(), retiring,
                None, released.8, units, decrement, refs, entered_release, id);
            let tracked result = (Ghost((Some(decrement), None)), released.2, None, released.3, released.4, Ghost(None), debt_release, settled, restored);
        }
        proof_with! { |= Tracked(result) }
        ()
    }
}
