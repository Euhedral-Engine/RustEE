// verus: proven
#![cfg(verus_keep_ghost)]
//! A fresh gate admits one reader. A contender using a prior sample
//! loses its comparison before that reader releases the gate.

use super::banks::counts::Ledger;
use super::gate::BankGate;
use crate::pool::banked_lifo::banks::readers::{Readers, changed, missing, recorded, turnover};
use crate::pool::banked_lifo::gate::traffic::rises;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[verus_verify]
#[verus_spec(success =>
    with Ghost(ns): Ghost<int>, Ghost(head): Ghost<(CellId, InstanceId)>, Tracked(initial): Tracked<ViewSeen>, Tracked(other): Tracked<ViewSeen>
    ensures success,
)]
pub(super) fn first_reader_uses_one_entry() -> bool {
    proof_decl! { let tracked started; let tracked mut view = initial; }
    let gate = {
        proof_with! { Ghost(ns), Ghost((head.0, head.1, 0u32)), Ghost(true), Ghost(None) => Tracked(started) }
        BankGate::new(false)
    };
    proof_decl! { let tracked read; }
    let observed = {
        proof_with! { Tracked(&mut view), Tracked(Some(&started.1)) => Tracked(read) }
        gate.load()
    };
    proof_decl! {
        let tracked mut contender = other;
        let tracked stale;
        let tracked mut ledger = Ledger::new();
        let tracked mut second = Ledger::new();
        let tracked receipt;
    }
    let prior = {
        proof_with! { Tracked(&mut contender), Tracked(Some(&started.1)) => Tracked(stale) }
        gate.load()
    };
    let result = {
        proof_with! { Tracked(&mut view), Tracked(&read), Tracked(Some(started.1)), Tracked(None), Tracked(&mut ledger), Tracked(None), Tracked(None) => Tracked(receipt) }
        gate.try_enter(observed)
    };
    proof! {
        assert(result.is_ok());
        let row: Readers = (Seq::empty(), receipt.2@);
        assert(ledger.covers(row));
        assert(ledger.visits == 1);
        let rows = seq![row];
        let first = gate.first();
        let h = row.1.unwrap().1.hist();
        assert(recorded(rows, gate.loc(), h, first + 1, (0nat, 0nat)));
        assert(rises(h, first, first + 1) =~= set![first + 1]);
        assert(!missing(rows, gate.loc(), h, first, first + 1));
        assert(!changed(row, 0));
        turnover(rows, seq![0nat], Map::empty(), 1, gate.loc(), h, first, first + 1, first, first + 1, 0);
        assert(first + 1 + h.value(first + 1) == first + 2);
    }
    let reader = result.unwrap();
    proof_decl! { let tracked departed; let tracked failed; let tracked live = reader.lease(); }
    let lost = {
        proof_with! { Tracked(&mut contender), Tracked(&stale), Tracked(None), Tracked(Some(live)), Tracked(&mut second), Tracked(None), Tracked(None) => Tracked(failed) }
        gate.try_enter(prior)
    };
    proof! {
        assert(lost == Err(1u64));
        assert(ledger.totals == (0nat, 0nat));
        reveal(Ledger::after);
        assert(second.covers((Seq::empty(), None)));
        assert(second.totals == (1nat, 0nat));
        let loss = failed.0.unwrap();
        let next = failed.1.unwrap();
        assert(next.at() == gate.first() + 1);
        assert(loss.event.weak == Some(false));
        assert(loss.event.success_order == Ordering::AcqRel);
        assert(loss.event.failure_order == Some(Ordering::Acquire));
        assert(second.rows[0] =~= seq![(stale, next, loss)]);
        assert(second.rows =~= seq![seq![(stale, next, loss)], Seq::empty()]);
        assert(second.exact(seq![seq![(stale, next, loss)], Seq::empty()]));
    }
    proof_with! { Tracked(&mut view) => Tracked(departed) }
    reader.release();
    proof! {
        assert(departed.event.load_timestamp == gate.first() + 1);
        assert(departed.event.load_timestamp == receipt.2@.unwrap().2.load_timestamp + 1);
    }
    true
}
