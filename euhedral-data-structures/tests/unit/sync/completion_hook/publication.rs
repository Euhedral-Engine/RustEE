// verus: proven
#![cfg(verus_keep_ghost)]
//! An unshared hook wins its initial fire and any repeat observes that publication and returns false.

use super::registration::UnsharedHook;
use super::wake::{DeliveryCut, accepted_ran_once_refused_never};
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

pub(super) fn delivery_and_refusal_from_unshared_hook(
    Ghost(namespace): Ghost<int>,
    Tracked(slot_credit): Tracked<OpenInvariantCredit>,
    Tracked(ledger_credit): Tracked<OpenInvariantCredit>,
)
    opens_invariants any
{
    let fresh = UnsharedHook::<u64>::new(Ghost(namespace));
    let (reg_res, Tracked(decision), _, _reg_called, _, _, Tracked(offer)) =
        fresh.register_unshared(55u64, |_v: u64| {});
    let (hook, _won, fire_called, Tracked(first_receipt), Tracked(fire_ran), Tracked(fire_runs), _, _) =
        fresh.fire_first(|_v: u64| {});
    proof {
        let tracked ran_ref = if fire_ran.is_some() { Some(fire_ran.tracked_borrow()) } else { None };
        let tracked cut: DeliveryCut = accepted_ran_once_refused_never(
            &hook, slot_credit, ledger_credit, 55u64, &decision, &offer, &first_receipt,
            &fire_runs, fire_called@, ran_ref,
        );
        if reg_res.is_err() {
            assert(!fire_runs.value().contains(decision.element().0));
        }
        if reg_res.is_ok() && cut.active.is_empty() {
            assert(cut.run.is_some());
            assert(cut.run.unwrap().value().contains(decision.element().0));
            if fire_runs.key() == cut.run.unwrap().key() {
                assert(fire_called@ == Some((55u64, decision.element().0)));
            }
        }
    }
}

pub(super) fn fire_and_repeat(Ghost(namespace): Ghost<int>) -> ((won, repeated): (bool, bool))
    ensures won && !repeated,
    opens_invariants any
{
    let fresh = UnsharedHook::<u64>::new(Ghost(namespace));
    let (hook, won, _, Tracked(receipt), _, Tracked(runs), Tracked(write), Tracked(view)) =
        fresh.fire_first(|_| {});
    let (repeated, _, Tracked(second), _, Tracked(later), Tracked(next_runs), Tracked(next_write), _) =
        hook.fire(|_| {}, Tracked(Some(view)));
    proof {
        hook.protocol_key_agrees();
        let initial = hook.fired_initial();
        let location = hook.fired_loc();
        let first_write = EventKind::Write { location, timestamp: initial + 1, seq_cst: true };
        assert(won);
        assert(write.value().occurred() && write.value().execution() == execution());
        assert(write.instance_id() == hook.id() && write.key() == runs.key());
        assert(write.value().kind() == first_write);
        assert(next_write.value().occurred() && next_write.value().execution() == execution());
        assert(next_write.instance_id() == hook.id() && next_write.key() == next_runs.key());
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
        assert(receipt.element() == write.key());
        hook.first_receipt_matches_claim(&receipt, &prior.claim);
        assert(prior.claim.value() == write.key());
    }
    (won, repeated)
}

} // verus!
