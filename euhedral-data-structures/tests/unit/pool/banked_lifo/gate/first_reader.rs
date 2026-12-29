// verus: proven
#![cfg(verus_keep_ghost)]
//! A fresh gate admits the reserved reader and accounts for the subsequent release.

use super::gate::BankGate;
use crate::pool::banked_lifo::banks::readers::{Readers, changed, missing, recorded, turnover};
use crate::pool::banked_lifo::gate::traffic::rises;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[verus_verify]
#[verus_spec(success =>
    with Ghost(ns): Ghost<int>, Ghost(head): Ghost<(CellId, InstanceId)>, Tracked(initial): Tracked<ViewSeen>
    ensures success,
)]
pub(super) fn first_reader_uses_one_entry() -> bool {
    proof_decl! { let tracked started; let tracked mut view = initial; }
    let gate = {
        proof_with! { Ghost(ns), Ghost((head.0, head.1, 0u32)), Ghost(true) => Tracked(started) }
        BankGate::new(false)
    };
    proof_decl! { let tracked read; }
    let observed = {
        proof_with! { Tracked(&mut view), Tracked(Some(&started.1)) => Tracked(read) }
        gate.load()
    };
    proof_decl! { let tracked receipt; }
    let result = {
        proof_with! { Tracked(&mut view), Tracked(&read), Tracked(Some(started.1)) => Tracked(receipt) }
        gate.try_enter(observed)
    };
    proof! {
        assert(result.is_ok());
        let row: Readers = (Seq::empty(), receipt.2@);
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
    proof_decl! { let tracked departed; }
    proof_with! { Tracked(&mut view) => Tracked(departed) }
    reader.release();
    proof! {
        assert(departed.event.load_timestamp == gate.first() + 1);
        assert(departed.event.load_timestamp == receipt.2@.unwrap().2.load_timestamp + 1);
    }
    true
}
