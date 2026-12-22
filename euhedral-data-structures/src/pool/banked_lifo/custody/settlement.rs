// verus: proven
//! Reading and paying a cohort record's predecessor debt.

use super::super::encoding::FIRST_EPOCH;
use super::super::record::NO_DEBT;
#[cfg(verus_keep_ghost)]
use super::super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::RecordSupport;
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtDischarged, DebtSettlement,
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

#[cfg(verus_keep_ghost)]
mod receipt;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use receipt::DebtSettlementReceipt;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<RecordSupport>,
            Ghost(amount): Ghost<u64>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>
            -> result: Tracked<(RecordSupport, Ghost<DebtSettlement>, Option<DebtDischarged>)>
        requires
            self.debt_settlement_input(id, held, amount, commit, old(vs)@),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
        ensures
            final(vs)@.contains(old(vs)@),
            result@.2 == result@.1@.discharged,
            result@.1@.returned.is_some() ==> result@.2.is_some(),
            result@.1@.discharged.is_some() == result@.1@.decremented.is_some(),
            result@.1@.discharged.is_some() ==> {
                &&& result@.1@.decremented.is_some()
                &&& commit.is_some()
                &&& commit.unwrap().value().installed() && commit.unwrap().value().units.is_some()
                &&& {
                    let paid = result@.1@.discharged.unwrap();
                    let (entered, decrement) = result@.1@.decremented.unwrap();
                    let units = commit.unwrap().value().units.unwrap();
                    &&& self.record_at(units.publication.value().binding.key.index)
                    &&& result@.1@.predecessor == Some(decrement.subject)
                    &&& decrement.subject == ((units.publication.instance_id(), units.birth), units.publication.value())
                    &&& paid.instance_id() == self.debt_id() && paid.key() == commit.unwrap().key()
                    &&& paid.value().units() == units
                    &&& paid.value().witnessed(self, paid.key(), units, entered,
                        decrement, result@.1@.returned, final(vs)@)
                }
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
                proof_with! { |= Tracked((held, Ghost(receipt), None)) }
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
                proof_with! { |= Tracked((original, Ghost(receipt), None)) }
                ()
            };
        }
        proof_decl! {
            assert(commit.is_some() && checked.1.is_some());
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
                    let tracked predecessor = paid.2.tracked_borrow().borrow_units();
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
            proof_decl! { let ghost entered = vs@; let tracked released; }
            proof! { born = Some((birth_read.0, birth_read.1, birth, entered)); }
            proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None), Tracked(paid.2) => Tracked(released) }
            self.release_record(debt, birth as u64 + 1);
            proof_decl! { let tracked discharge_credit = create_open_invariant_credit(); }
            proof! {
                returned = released.0@.1;
                if released.0@.0.is_some() {
                    let decrement = released.0@.0.unwrap();
                    assert(released.6.is_some());
                    assert(predecessor == Some(decrement.subject));
                    decremented = Some((entered, decrement));
                    let tracked (paying, seal) = released.6.tracked_unwrap();
                    let tracked custody = self.debt_custody.borrow();
                    open_atomic_invariant_in_proof!(discharge_credit => custody.inner() => state => {
                        discharged = Some(DebtCustody::discharge(&mut state, paying, seal));
                    });
                }
            }
        }
        proof_decl! {
            let tracked updated = paid.3;
            let ghost receipt = DebtSettlement {
                subject, checked: check, exchanged: exchange, birth_read: born, predecessor, decremented, returned, discharged,
            };
        }
        proof_with! { |= Tracked((updated, Ghost(receipt), discharged)) }
        ()
    }
}
