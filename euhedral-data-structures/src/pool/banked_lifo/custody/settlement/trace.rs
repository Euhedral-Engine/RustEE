// verus: proven
//! Ordered physical observations from predecessor settlement.

use super::BankedLifo;
use crate::pool::banked_lifo::encoding::FIRST_EPOCH;
use crate::pool::banked_lifo::record::NO_DEBT;
use crate::pool::banked_lifo::trusted::debt_calls::{DebtCommitted, DebtKey, DebtSettlement};
use crate::pool::banked_lifo::trusted::refs_model::RecordPublication;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{load_relaxed, update_success};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

impl DebtSettlement {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, id: usize, subject: Option<(DebtKey, RecordPublication)>,
        commit: Option<&DebtCommitted>, started: ThreadView, finished: ThreadView,
    ) -> bool {
        &&& finished.contains(started)
        &&& self.subject == subject
        &&& self.predecessor == if commit.is_some() { commit.unwrap().value().install.previous_origin } else { None }
        &&& self.discharged.is_some() == self.decremented.is_some()
        &&& self.discharged.is_some() ==> {
            &&& self.decremented.is_some()
            &&& commit.is_some()
            &&& commit.unwrap().value().installed() && commit.unwrap().value().units.is_some()
            &&& {
                let paid = self.discharged.unwrap();
                let (entered, decrement) = self.decremented.unwrap();
                let units = commit.unwrap().value().units.unwrap();
                &&& lifo.record_at(units.publication.value().binding.key.index)
                &&& units.publication.value().binding.key.index < lifo.records@.len()
                &&& self.predecessor == Some(decrement.subject)
                &&& decrement.subject == ((units.publication.instance_id(), units.birth), units.publication.value())
                &&& paid.instance_id() == lifo.debt_id() && paid.key() == commit.unwrap().key()
                &&& paid.value().units() == units
                &&& paid.value().witnessed(lifo, paid.key(), units, entered,
                    decrement, self.returned, finished)
            }
        }
        &&& self.returned.is_some() ==> self.discharged.is_some()
        &&& self.checked.is_some() == (id != FIRST_EPOCH)
        &&& subject.is_some() == (id != FIRST_EPOCH)
        &&& subject.is_some() ==> {
            &&& lifo.record_at(id)
            &&& id < lifo.records@.len()
        }
        &&& self.exchanged.is_some() ==
            (self.checked.is_some() && self.checked.unwrap().2 != NO_DEBT as u64)
        &&& self.checked.is_some() ==> {
            let (point, event, value, sampled) = self.checked.unwrap();
            let initial = subject.unwrap().1.fields.debt;
            &&& initial.last <= event.timestamp
            &&& if initial.last == event.timestamp { value == initial.point.hist().value(initial.last) }
                else { value == NO_DEBT as u64 }
            &&& point.loc() == lifo.records@[id as int].debt_loc() && event.order == Ordering::Relaxed
            &&& load_relaxed(point, started, sampled, value, event.timestamp, event.message_view)
            &&& finished.contains(sampled)
            &&& if self.exchanged.is_some() {
                let (before, after, paid, exchanged) = self.exchanged.unwrap();
                let origin = commit.unwrap().value();
                &&& commit.is_some()
                &&& paid.birth == subject.unwrap().0.1 && paid.record == origin.candidate.binding.key
                &&& paid.record == lifo.records@[id as int].key()
                &&& before.loc() == point.loc() && after.loc() == point.loc()
                &&& paid.event.success_order == Ordering::AcqRel
                &&& paid.event.failure_order.is_none() && paid.event.weak.is_none()
                &&& before.hist().is_max_timestamp(paid.event.load_timestamp)
                &&& after.hist().is_max_timestamp(paid.event.load_timestamp + 1)
                &&& update_success(before, after, sampled, exchanged, paid.value, NO_DEBT as u64,
                    Ordering::AcqRel, paid.event)
                &&& finished.contains(exchanged)
                &&& self.birth_read.is_some() == (paid.value != NO_DEBT as u64)
                &&& if self.birth_read.is_some() {
                    let (born_point, birth_event, birth, read_view) = self.birth_read.unwrap();
                    let written = origin.candidate.fields.birth;
                    &&& paid.value == origin.previous as u64 && paid.event.load_timestamp == initial.last
                    &&& born_point == written.point && born_point.loc() == lifo.records@[id as int].birth_loc()
                    &&& birth_event.order == Ordering::Relaxed && birth_event.timestamp == written.last
                    &&& load_relaxed(born_point, exchanged, read_view, birth, birth_event.timestamp, birth_event.message_view)
                    &&& origin.amount == birth as u64 + 1
                    &&& finished.contains(read_view)
                    &&& paid.value == FIRST_EPOCH as u64 ==> finished == read_view
                } else {
                    &&& paid.event.load_timestamp > initial.last
                    &&& finished == exchanged
                }
                &&& self.decremented.is_some() ==
                    (paid.value != NO_DEBT as u64 && paid.value != FIRST_EPOCH as u64)
                &&& if self.decremented.is_some() {
                    let (entered, decrement) = self.decremented.unwrap();
                    let index = paid.value as usize;
                    let predecessor = lifo.records@[index as int].ref_count();
                    &&& index < lifo.records@.len()
                    &&& self.birth_read.is_some()
                    &&& entered == self.birth_read.unwrap().3
                    &&& finished.contains(decrement.view)
                    &&& decrement.witnessed(predecessor, origin.amount, entered)
                    &&& Some(decrement.subject) == self.predecessor
                    &&& self.returned.is_some() == (decrement.before == origin.amount)
                    &&& self.returned.is_some() ==> {
                        let (returned, returned_view) = self.returned.unwrap();
                        &&& returned_view.contains(decrement.view)
                        &&& lifo.free_records.released(paid.value as usize, returned, returned_view, finished)
                    }
                } else { self.returned.is_none() }
            } else {
                &&& finished == sampled
                &&& self.birth_read.is_none()
                &&& self.decremented.is_none()
                &&& self.returned.is_none()
            }
        }
        &&& id == FIRST_EPOCH ==> {
            &&& finished == started
            &&& self.birth_read.is_none()
            &&& self.decremented.is_none()
            &&& self.returned.is_none()
        }
    }
}

} // verus!
