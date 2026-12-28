// verus: proven
//! Reading and paying a cohort record's predecessor debt.

use super::super::encoding::FIRST_EPOCH;
use super::super::record::NO_DEBT;
#[cfg(verus_keep_ghost)]
use super::super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::super::trusted::SlotActor;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{BackingPred, RecordSupport};
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtDischarged, DebtSettlement,
};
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
mod receipt;
#[cfg(verus_keep_ghost)]
mod trace;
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
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>,
            Tracked(sponsor): Tracked<SlotActor>
            -> result: Tracked<(RecordSupport, DebtSettlementReceipt, SlotActor)>
        requires
            self.debt_settlement_input(id, held, amount, commit, old(vs)@),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
            sponsor.instance_id() == self.slot_actor_id() && sponsor.value().can_pay_debt(),
            commit.is_some() ==> sponsor.value().may_pay(commit.unwrap().key()),
        ensures
            final(vs)@.contains(old(vs)@),
            id == FIRST_EPOCH ==> result@.0 == held,
            result@.2 == sponsor,
            result@.1.discharged().is_some() ==> result@.1.discharged().unwrap().value().actor() == Some(sponsor),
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
            {
                let subject = if held.snapshot().is_some() {
                    let units = held.snapshot().unwrap();
                    Some(((units.publication.instance_id(), units.birth), units.publication.value()))
                } else { None };
                &&& result@.1.for_head(self, id, subject, commit, old(vs)@, final(vs)@)
                &&& result@.1.finished() == final(vs)@
            },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the original record lifetime on the unit result"
    )]
    pub(in crate::pool::banked_lifo) fn settle_debt(&self, id: usize) {
        proof_decl! { let ghost started = vs@; }
        if id == FIRST_EPOCH {
            return {
                proof_decl! { let ghost trace = DebtSettlement {
                    subject: None, checked: None, exchanged: None, birth_read: None,
                    predecessor: None, decremented: None, returned: None, discharged: None,
                };
                    let tracked receipt = DebtSettlementReceipt::issue(self, trace, started, vs@, None, None, None);
                }
                proof_with! { |= Tracked((held, receipt, sponsor)) }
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
            proof! {
                if commit.is_some() {
                    self.project_record_at(id);
                    let initial = units.publication.value().fields.debt;
                    assert(initial.point.hist().contains_timestamp(initial.last));
                    assert(checked.0@.1.timestamp > initial.last);
                    assert(checked.2.is_some() && checked.2.unwrap().matches(commit.unwrap().key()));
                }
            }
            return {
                proof_decl! { let ghost trace = DebtSettlement {
                    subject, checked: check, exchanged: None, birth_read: None, predecessor, decremented: None, returned: None, discharged: None,
                };
                    let tracked receipt = DebtSettlementReceipt::issue(self, trace, started, vs@, checked.2, None, None);
                }
                proof_with! { |= Tracked((original, receipt, sponsor)) }
                ()
            };
        }
        proof_decl! {
            assert(commit.is_some() && checked.1.is_some());
            self.project_record_at(id);
            let tracked receipt = commit.tracked_unwrap();
            let tracked attempt = checked.1.tracked_unwrap();
            let tracked paid;
        }
        let debt = {
            proof_with! { Tracked(&mut *vs), Tracked(original), Tracked(self.backing.borrow()), Ghost(amount), Tracked(attempt),
            Tracked(self.debt_custody.borrow()), Tracked(receipt), Tracked(Some(sponsor)) => Tracked(paid) }
            record.take_debt()
        } as usize;
        proof_decl! {
            let ghost exchanged_view = vs@;
            let ghost exchange = Some((paid.0@.0, paid.0@.1, paid.1.value(), exchanged_view));
            let ghost mut born = None;
            let ghost mut decremented = None;
            let ghost mut returned = None;
        }
        proof_decl! {
            let tracked mut discharged = None;
            let tracked mut bitmap = None;
            let tracked mut available_actor = paid.4;
        }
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
            proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None), Tracked(paid.2), Tracked(None), Tracked(None) => Tracked(released) }
            self.release_record(debt, birth as u64 + 1);
            proof_decl! {
                let tracked discharge_credit = create_open_invariant_credit();
                let tracked backing_credit = create_open_invariant_credit();
            }
            proof! {
                returned = released.0@.1;
                if released.0@.0.is_some() {
                    let decrement = released.0@.0.unwrap();
                    assert(released.6.is_some());
                    assert(predecessor == Some(decrement.subject));
                    decremented = Some((entered, decrement));
                    let tracked (paying, seal) = released.6.tracked_unwrap();
                    let tracked custody = self.debt_custody.borrow();
                    let tracked backing = self.backing.borrow();
                    open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        open_atomic_invariant_in_proof!(discharge_credit => custody.inner() => state => {
                            let tracked (completion, returned_actor) = DebtCustody::discharge(&mut state, &mut registered, paying, seal);
                            available_actor = returned_actor;
                            bitmap = DebtCustody::settled_bitmap(&state, &completion);
                            discharged = Some(completion);
                        });
                    });
                }
            }
        }
        proof_decl! {
            let tracked updated = paid.3;
            let ghost trace = DebtSettlement {
                subject, checked: check, exchanged: exchange, birth_read: born, predecessor, decremented, returned, discharged,
            };
            let tracked receipt = DebtSettlementReceipt::issue(self, trace, started, vs@, Some(paid.5), discharged, bitmap);
        }
        proof_decl! { let tracked returned = available_actor.tracked_unwrap(); }
        proof_with! { |= Tracked((updated, receipt, returned)) }
        ()
    }
}
