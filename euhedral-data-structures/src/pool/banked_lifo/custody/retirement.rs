// verus: proven
//! Settlement and retirement of cohort record references.

use super::super::encoding::FIRST_EPOCH;
use super::super::record::NO_DEBT;
#[cfg(verus_keep_ghost)]
use super::super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::super::trusted::RawActorRight;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::RecordSupport;
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::debt_calls::{DebtCommitted, DebtCustody, DebtKey, DebtSettlement};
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
use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{load_relaxed, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// The actual predecessor release completed, including the bitmap return when it was the last reference.
pub(in crate::pool::banked_lifo) ghost struct DebtPaymentDone {
    key: DebtKey,
    units: ReferenceUnits,
    entered: ThreadView,
    decrement: RecordDecrement,
    bitmap: Option<(IdRelease, ThreadView, bitmap_inventory::samples)>,
}

impl DebtPaymentDone {
    pub closed spec fn key(self) -> DebtKey { self.key }

    pub closed spec fn units(self) -> ReferenceUnits { self.units }

    pub(in crate::pool::banked_lifo) closed spec fn bitmap_receipt(self) -> Option<bitmap_inventory::samples> {
        if self.bitmap.is_some() { Some(self.bitmap.unwrap().2) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn project_bitmap(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits, entered: ThreadView, decrement: RecordDecrement,
        returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    )
        requires self.witnessed(lifo, key, units, entered, decrement, returned, finished),
        ensures
            self.bitmap_receipt().is_some() == returned.is_some(),
            returned.is_some() ==> {
                let (physical, observed) = returned.unwrap();
                &&& physical.occupation == units.publication.value().binding.occupation
                &&& lifo.free_records.released_at_revision(physical.occupation.index as usize, physical,
                    self.bitmap_receipt().unwrap(), observed, finished)
            },
    {
        if returned.is_some() {
            let (physical, observed) = returned.unwrap();
            assert(lifo.free_records.released_at_revision(units.publication.value().binding.key.index, physical,
                self.bitmap_receipt().unwrap(), observed, finished));
            assert(physical.occupation.index == units.publication.value().binding.key.index);
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn witnessed(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits,
        entered: ThreadView, decrement: RecordDecrement, returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    ) -> bool {
        let index = units.publication.value().binding.key.index;
        &&& self.key == key && self.units == units && self.entered == entered && self.decrement == decrement
        &&& returned.is_some() == self.bitmap.is_some()
        &&& self.bitmap.is_some() ==> {
            let (physical, observed, sample) = self.bitmap.unwrap();
            &&& returned == Some((physical, observed))
            &&& physical.occupation == units.publication.value().binding.occupation
            &&& observed.contains(decrement.view)
            &&& lifo.free_records.released_at_revision(index, physical, sample, observed, finished)
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<RecordSupport>,
            Ghost(amount): Ghost<u64>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>
            -> result: Tracked<(RecordSupport, Ghost<DebtSettlement>)>
        requires
            self.debt_settlement_input(id, held, amount, commit, old(vs)@),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
        ensures
            final(vs)@.contains(old(vs)@),
            result@.1@.discharged.is_some() == result@.1@.decremented.is_some(),
            result@.1@.discharged.is_some() ==> {
                let paid = result@.1@.discharged.unwrap();
                let (entered, decrement) = result@.1@.decremented.unwrap();
                &&& paid.instance_id() == self.debt_id() && paid.key() == commit.unwrap().key()
                &&& paid.value().witnessed(self, paid.key(), commit.unwrap().value().units.unwrap(), entered,
                    decrement, result@.1@.returned, final(vs)@)
            },
            id == FIRST_EPOCH ==> result@.0 == held,
            result@.0.snapshot().is_some() == held.snapshot().is_some(),
            result@.0.for_registry(self.backing_id()),
            result@.0.member.is_some() == held.member.is_some(),
            result@.0.member.is_some() ==> result@.0.member.unwrap().key() == held.member.unwrap().key(),
            result@.0.snapshot().is_some() ==> {
                let units = result@.0.snapshot().unwrap();
                &&& units.acquired(self.records@[id as int].ref_count(), final(vs)@, amount)
                &&& units.publication == held.snapshot().unwrap().publication && units.birth == held.snapshot().unwrap().birth
                &&& held.snapshot().unwrap().ordinary() ==> units.ordinary()
                &&& amount == 1 ==> units.raw_actor() == held.snapshot().unwrap().raw_actor()
            },
            result@.1@.subject == if held.snapshot().is_some() {
                let units = held.snapshot().unwrap();
                Some(((units.publication.instance_id(), units.birth), units.publication.value()))
            } else { None },
            result@.1@.checked.is_some() == (id != FIRST_EPOCH),
            result@.1@.predecessor == if commit.is_some() {
                commit.unwrap().value().install.previous_origin
            } else { None },
            result@.1@.exchanged.is_some() ==
                (result@.1@.checked.is_some() && result@.1@.checked.unwrap().2 != NO_DEBT as u64),
            result@.1@.checked.is_some() ==> {
                let (point, event, value, sampled) = result@.1@.checked.unwrap();
                let initial = held.snapshot().unwrap().publication.value().fields.debt;
                &&& initial.last <= event.timestamp
                &&& if initial.last == event.timestamp { value == initial.point.hist().value(initial.last) }
                    else { value == NO_DEBT as u64 }
                &&& point.loc() == self.records@[id as int].debt_loc() && event.order == Ordering::Relaxed
                &&& load_relaxed(point, old(vs)@, sampled, value, event.timestamp, event.message_view)
                &&& final(vs)@.contains(sampled)
                &&& if result@.1@.exchanged.is_some() {
                    let (before, after, paid, exchanged) = result@.1@.exchanged.unwrap();
                    let proof = commit.unwrap().value();
                    &&& paid.birth == held.snapshot().unwrap().birth && paid.record == proof.candidate.binding.key
                    &&& paid.record == self.records@[id as int].key()
                    &&& before.loc() == point.loc() && after.loc() == point.loc()
                    &&& paid.event.success_order == Ordering::AcqRel
                    &&& paid.event.failure_order.is_none() && paid.event.weak.is_none()
                    &&& before.hist().is_max_timestamp(paid.event.load_timestamp)
                    &&& after.hist().is_max_timestamp(paid.event.load_timestamp + 1)
                    &&& update_success(before, after, sampled, exchanged, paid.value, NO_DEBT as u64,
                        Ordering::AcqRel, paid.event)
                    &&& final(vs)@.contains(exchanged)
                    &&& result@.1@.birth_read.is_some() == (paid.value != NO_DEBT as u64)
                    &&& if result@.1@.birth_read.is_some() {
                        let (born_point, birth_event, birth, read_view) = result@.1@.birth_read.unwrap();
                        let written = proof.candidate.fields.birth;
                        &&& paid.value == proof.previous as u64 && paid.event.load_timestamp == initial.last
                        &&& born_point == written.point && born_point.loc() == self.records@[id as int].birth_loc()
                        &&& birth_event.order == Ordering::Relaxed && birth_event.timestamp == written.last
                        &&& load_relaxed(born_point, exchanged, read_view, birth, birth_event.timestamp, birth_event.message_view)
                        &&& proof.amount == birth as u64 + 1
                        &&& final(vs)@.contains(read_view)
                        &&& paid.value == FIRST_EPOCH as u64 ==> final(vs)@ == read_view
                    } else {
                        &&& paid.event.load_timestamp > initial.last
                        &&& final(vs)@ == exchanged
                    }
                    &&& result@.1@.decremented.is_some() ==
                        (paid.value != NO_DEBT as u64 && paid.value != FIRST_EPOCH as u64)
                    &&& if result@.1@.decremented.is_some() {
                        let (entered, decrement) = result@.1@.decremented.unwrap();
                        let predecessor = self.records@[paid.value as int].ref_count();
                        &&& result@.1@.birth_read.is_some()
                        &&& entered == result@.1@.birth_read.unwrap().3
                        &&& final(vs)@.contains(decrement.view)
                        &&& decrement.witnessed(predecessor, proof.amount, entered)
                        &&& Some(decrement.subject) == result@.1@.predecessor
                        &&& result@.1@.returned.is_some() == (decrement.before == proof.amount)
                        &&& result@.1@.returned.is_some() ==> {
                            let (returned, returned_view) = result@.1@.returned.unwrap();
                            &&& returned_view.contains(decrement.view)
                            &&& self.free_records.released(paid.value as usize, returned, returned_view, final(vs)@)
                        }
                    } else { result@.1@.returned.is_none() }
                } else {
                    &&& final(vs)@ == sampled
                    &&& result@.1@.birth_read.is_none()
                    &&& result@.1@.decremented.is_none()
                    &&& result@.1@.returned.is_none()
                }
            },
            id == FIRST_EPOCH ==> {
                &&& final(vs)@ == old(vs)@
                &&& result@.1@.birth_read.is_none()
                &&& result@.1@.decremented.is_none()
                &&& result@.1@.returned.is_none()
            },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the original record lifetime on the unit result"
    )]
    pub(in crate::pool::banked_lifo) fn settle_debt(&self, id: usize) {
        if id == FIRST_EPOCH {
            return {
                proof_decl! { let ghost receipt = DebtSettlement {
                    subject: None, checked: None, exchanged: None, birth_read: None,
                    predecessor: None, decremented: None, returned: None, discharged: None,
                }; }
                proof_with! { |= Tracked((held, Ghost(receipt))) }
                ()
            };
        }
        let record = &self.records[id];
        proof_decl! {
            let tracked original = held;
            let ghost units = original.snapshot().unwrap();
            let ghost subject = Some(((units.publication.instance_id(), units.birth), units.publication.value()));
            let ghost predecessor = if commit.is_some() { commit.unwrap().value().install.previous_origin } else { None };
            let tracked checked;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(&original), Tracked(self.backing.borrow()), Ghost(amount) => Tracked(checked) }
            record.debt()
        };
        proof_decl! { let ghost check = Some((checked.0@.0, checked.0@.1, before, vs@)); }
        if before == NO_DEBT as u64 {
            return {
                proof_decl! { let ghost receipt = DebtSettlement {
                    subject, checked: check, exchanged: None, birth_read: None, predecessor, decremented: None, returned: None, discharged: None,
                }; }
                proof_with! { |= Tracked((original, Ghost(receipt))) }
                ()
            };
        }
        proof_decl! {
            let tracked receipt = commit.tracked_unwrap();
            let tracked attempt = checked.1.tracked_unwrap();
            let tracked paid;
        }
        let debt = {
            proof_with! { Tracked(&mut *vs), Tracked(original), Tracked(self.backing.borrow()), Ghost(amount), Tracked(attempt),
            Tracked(self.debt_custody.borrow()), Tracked(receipt) => Tracked(paid) }
            record.take_debt()
        } as usize;
        proof_decl! {
            let ghost exchanged_view = vs@;
            let ghost exchange = Some((paid.0@.0, paid.0@.1, paid.1.value(), exchanged_view));
            let ghost mut born = None;
            let ghost mut decremented = None;
            let ghost mut returned = None;
        }
        proof_decl! { let tracked mut discharged = None; }
        if debt != NO_DEBT {
            proof_decl! { let ghost birth_read; }
            let birth = {
                proof_with! { Tracked(&mut *vs), Tracked(&paid.3), Tracked(self.backing.borrow()), Ghost(amount) => Ghost(birth_read) }
                record.birth()
            };
            proof_decl! {
                if paid.2.is_some() {
                    let tracked predecessor = paid.2.tracked_borrow();
                    let ghost key = predecessor.publication.value().binding.key;
                    let ghost cell = self.records@[debt as int];
                    assert(cell.key() == key);
                    assert(paid.2.is_some() == (debt != FIRST_EPOCH));
                    assert(receipt.value().amount == birth + 1);
                    receipt.value().project_install();
                    assert(predecessor.ordinary());
                    predecessor.forward_for(key, exchanged_view, vs@, receipt.value().amount);
                    self.project_record_at(debt);
                    assert(predecessor.acquired(cell.ref_count(), vs@, receipt.value().amount));
                }
            }
            proof_decl! { let ghost entered = vs@; let tracked released; let ghost owed = paid.2; }
            proof! { born = Some((birth_read.0, birth_read.1, birth, entered)); }
            proof_with! { Tracked(&mut *vs), Tracked(paid.2), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None) => Tracked(released) }
            self.release_record(debt, birth as u64 + 1);
            proof_decl! { let tracked discharge_credit = create_open_invariant_credit(); }
            proof! {
                returned = released.0@.1;
                if released.0@.0.is_some() {
                    let decrement = released.0@.0.unwrap();
                    decremented = Some((entered, decrement));
                    let tracked paying = paid.4.tracked_unwrap();
                    let ghost bitmap = if returned.is_some() {
                        Some((returned.unwrap().0, returned.unwrap().1, released.2.unwrap()))
                    } else { None };
                    let ghost done = DebtPaymentDone { key: receipt.key(), units: owed.unwrap(), entered, decrement, bitmap };
                    let tracked custody = self.debt_custody.borrow();
                    open_atomic_invariant_in_proof!(discharge_credit => custody.inner() => state => {
                        discharged = Some(DebtCustody::discharge(&mut state, paying, done));
                    });
                    assert(done.witnessed(self, receipt.key(), owed.unwrap(), entered, decrement, returned, vs@));
                }
            }
        }
        proof_decl! {
            let tracked updated = paid.3;
            let ghost receipt = DebtSettlement {
                subject, checked: check, exchanged: exchange, birth_read: born, predecessor, decremented, returned, discharged,
            };
        }
        proof_with! { |= Tracked((updated, Ghost(receipt))) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<Option<ReferenceUnits>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>, Ghost(actor): Ghost<Option<nat>>,
            Tracked(unspent): Tracked<Option<EscrowRight>>
            -> outcome: Tracked<(Ghost<(Option<RecordDecrement>, Option<(IdRelease, ThreadView)>)>,
                Option<RawActorRight>, Option<bitmap_inventory::samples>, Ghost<Option<RawRetainer>>, Option<RejectedHandoff>, Ghost<Option<RejectedRetirement>>)>
        requires
            held.is_some() == (id != FIRST_EPOCH), actor.is_some() ==> held.is_some(),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
            unspent.is_some() ==> {
                &&& held.is_some() && actor.is_none()
                &&& {
                    let units = held.unwrap();
                    &&& unspent.unwrap().instance_id() == units.publication.instance_id() && unspent.unwrap().key() == units.birth
                    &&& units.publication.value().initial_references() == refs
                }
            },
            held.is_some() ==> {
                let units = held.unwrap();
                &&& self.record_at(id)
                &&& units.acquired(self.records@[id as int].ref_count(), old(vs)@, refs)
                &&& carries_raw(units.token.multiset(), actor)
                &&& self.epoch_at(units.publication.value().epoch.index(), units.publication.value().epoch)

            },
        ensures
            final(vs)@.contains(old(vs)@),
            outcome@.1.is_some() == actor.is_some(),
            outcome@.1.is_some() ==> {
                let permit = outcome@.1.unwrap();
                permit.instance_id() == self.slot_actor_id()
                    && permit.key() == actor.unwrap() && permit.value().is_none()
            },
            outcome@.0@.0.is_some() == held.is_some(),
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
                    let units = held.unwrap();
                    dec.subject == ((units.publication.instance_id(), units.birth), units.publication.value())
                }
                &&& outcome@.0@.1.is_some() == (dec.before == refs)
                &&& if outcome@.0@.1.is_some() {
                    let (returned, entered) = outcome@.0@.1.unwrap();
                    &&& entered.contains(dec.view)
                    &&& self.free_records.released_at_revision(id, returned, outcome@.2.unwrap(), entered, final(vs)@)
                    &&& returned.occupation == held.unwrap().publication.value().binding.occupation
                } else { final(vs)@ == dec.view }
            } else { outcome@.0@.1.is_none() && final(vs)@ == old(vs)@ },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches record release evidence to the unit return"
    )]
    pub(in crate::pool::banked_lifo) fn release_record(&self, id: usize, refs: u64) {
        if id == FIRST_EPOCH {
            return {
                proof_with! { |= Tracked((Ghost((None, None)), None, None, Ghost(None), None, Ghost(None))) }
                ()
            };
        }
        let record = &self.records[id];
        proof_decl! {
            self.project_record_at(id);
            let tracked have = held.tracked_unwrap();
            let tracked catalog = if actor.is_some() { Some(self.slot_actor_catalog()) } else { None };
            let ghost subject = ((have.publication.instance_id(), have.birth), have.publication.value());
            let tracked released;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(have), Tracked(self.backing.borrow()), Tracked(catalog), Ghost(actor), Tracked(unspent) => Tracked(released) }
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
                let tracked ready_right = if returned.3.is_some() { returned.3 } else { released.2 };
                let tracked result = (Ghost((Some(decrement), Some((returned.0@, entered)))), ready_right,
                    Some(returned.1), released.3, released.4, returned.2);
            }
            return {
                proof_with! { |= Tracked(result) }
                ()
            };
        }
        proof_decl! { let tracked result = (Ghost((Some(decrement), None)), released.2, None, released.3, released.4, Ghost(None)); }
        proof_with! { |= Tracked(result) }
        ()
    }
}
