// verus: proven
#![cfg(verus_keep_ghost)]
//! A repeat observes the preceding publication even if neither call won.

use super::registration::Hook;
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution};
use vstd::prelude::*;

verus! {

pub(super) fn fire_and_repeat(Ghost(namespace): Ghost<int>) -> ((won, repeated): (bool, bool))
    ensures !repeated,
    opens_invariants any
{
    let hook = Hook::<u64>::new(Ghost(namespace));
    let (won, _, Tracked(first), _, Tracked(already), Tracked(runs), Tracked(write), Tracked(view)) =
        hook.fire(|_| {}, Tracked(None));
    let (repeated, _, Tracked(second), _, Tracked(later), Tracked(next_runs), Tracked(next_write), _) =
        hook.fire(|_| {}, Tracked(Some(view)));
    proof {
        hook.fired.protocol_key_agrees();
        let tracked ledger = hook.fired.tracked_ledger();
        let initial = hook.fired.initial();
        let location = hook.fired.loc();
        let first_write = EventKind::Write { location, timestamp: initial + 1, seq_cst: true };
        assert(write.value().occurred() && write.value().execution() == execution());
        assert(write.instance_id() == ledger.id() && write.key() == runs.key());
        assert(won == (write.value().kind() == first_write));
        assert(next_write.value().occurred() && next_write.value().execution() == execution());
        assert(next_write.instance_id() == ledger.id() && next_write.key() == next_runs.key());
        assert(match (write.value().kind(), next_write.value().kind()) {
            (EventKind::Write { timestamp: a, .. }, EventKind::Write { timestamp: b, location: loc, seq_cst }) =>
                a < b && initial + 1 < b && loc == location && seq_cst,
            _ => false,
        });
        assert(!repeated && second.is_none());
        assert(write.value() != next_write.value());
        if write.key() == next_write.key() {
            write.agree(&next_write);
        }
        assert(runs.key() != next_runs.key());
        let tracked prior = later.tracked_unwrap();
        assert(prior.publication == next_write.value());
        if won {
            let tracked receipt = first.tracked_unwrap();
            assert(receipt.element() == write.key());
            ledger.first_receipt_matches_claim(&receipt, &prior.claim);
            assert(prior.claim.value() == write.key());
        } else {
            let tracked previous = already.tracked_unwrap();
            assert(previous.publication == write.value());
            assert(match write.value().kind() {
                EventKind::Write { location: loc, timestamp, seq_cst } =>
                    loc == location && seq_cst && initial + 1 < timestamp,
                _ => false,
            });
            previous.claim.agree(&prior.claim);
            assert(previous.claim.value() == prior.claim.value());
            assert(prior.claim.value() != runs.key() && prior.claim.value() != next_runs.key());
        }
    }
    (won, repeated)
}

} // verus!
