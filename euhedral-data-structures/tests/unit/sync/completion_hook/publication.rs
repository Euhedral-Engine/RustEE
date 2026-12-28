// verus: proven
#![cfg(verus_keep_ghost)]
//! An unshared hook wins its initial fire and any repeat observes that publication and returns false.

use super::registration::UnsharedHook;
use super::wake::{DeliveryCut, accepted_ran_once_refused_never};
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

/// Exercise the actual decision, invocation and repeated fire without a quiescence hypothesis.
pub(super) fn one_pending_callback(Ghost(namespace): Ghost<int>, first: u64, second: u64)
    opens_invariants any
{
    let mut fresh = UnsharedHook::<u64>::with_access(Ghost(namespace), Ghost(true));
    let (accepted, Tracked(chosen), _, inline, _, _, Tracked(offer)) =
        fresh.register_ordered(first, |_value: u64| {});
    proof {
        assert(accepted.is_ok() && inline@.is_none());
        assert(fresh.pending() == Some((first, chosen.element().0)));
    }
    let (refused, Tracked(other), _, called, _, _, _) =
        fresh.register_ordered(second, |_value: u64| {});
    proof {
        assert(refused == Err(second));
        assert(called@.is_none());
        assert(other.element().0 != chosen.element().0);
        assert(fresh.pending() == Some((first, chosen.element().0)));
    }
    let (hook, won, fired, _, Tracked(ran), Tracked(runs), _, Tracked(view)) =
        fresh.fire_first(|_value: u64| {});
    proof {
        let id = chosen.element().0;
        assert(won && fired@ == Some((first, id)));
        assert(offer.names(hook.id(), id, first));
        assert(ran.is_some() && ran.unwrap().element() == id);
        assert(runs.value() == Set::empty().insert(id));
        assert(!runs.value().contains(other.element().0));
    }
    let (repeated, again, _, Tracked(next), _, Tracked(more), _, _) =
        hook.fire(|_value: u64| {}, Tracked(Some(view)));
    proof {
        assert(!repeated && again@.is_none());
        assert(next.is_none() && more.value().is_empty());
    }
}

/// A callback that observes publication can register a second callback on the same hook.
pub(super) fn register_from_a_callback(Ghost(namespace): Ghost<int>)
    opens_invariants any
{
    let fresh = UnsharedHook::<u64>::with_access(Ghost(namespace), Ghost(true));
    let (hook, won, called, _, _, _, _, view) = fresh.fire_first(|_| {});
    proof {
        assert(won && called@.is_none());
        hook.protocol_key_agrees();
        assert(hook.fired_initial() < hook.timestamp(view@@).unwrap());
    }
    let shared = &hook;
    let (outer, Tracked(decision), _, ran, _, _, _) =
        hook.register_after(4u64, move |value: u64| {
            let (inner, Tracked(id), _, nested, _, _, _) =
                shared.register_after(value, |_v: u64| {}, view);
            proof {
                assert(inner.is_ok());
                assert(nested@ == Some((value, id.element().0)));
            }
        }, view);
    proof {
        assert(outer.is_ok());
        assert(ran@ == Some((4u64, decision.element().0)));
    }
}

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
