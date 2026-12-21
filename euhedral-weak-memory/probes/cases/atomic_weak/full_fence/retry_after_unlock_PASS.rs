// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakBool};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[allow(unused_variables, reason = "Verus uses receipts and thread witnesses erased by Rust")]
pub fn retry_after_fence_cannot_read_a_claim_before_unlock(
    claim: &PAtomicWeakBool,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(points_to): Tracked<&mut AtomicPointsTo<bool>>,
)
    requires
        claim.loc() == old(points_to).loc(),
{
    let mut local = LocalOrder::begin();
    let (Ghost(store), Ghost(unlock), releasing) = claim.store_event(
        false, Ordering::Release, &mut local, Tracked(view), Tracked(points_to),
    );
    let (Ghost(barrier), fencing) = fence_sc(&mut local, Tracked(view));
    let (_, _, Ghost(recheck), rechecking) = claim.load_sc_event(
        &mut local, Tracked(view), Tracked(&*points_to),
    );
    let (result, Ghost(update), Ghost(retry), retrying) = claim.compare_exchange_sc_event(
        false, true, &mut local, Tracked(view), Tracked(points_to),
    );
    proof {
        let tracked fencing = fencing.get();
        releasing.get().agrees(fencing);
        let tracked rechecking = rechecking.get();
        fencing.agrees(rechecking);
        rechecking.agrees(retrying.get());
        if result.is_err() {
            sequenced_before_transitive(barrier, recheck, retry);
            retry_after_fence(
                unlock, barrier, retry, claim.loc(), store.timestamp, update.load_timestamp,
            );
            assert(store.timestamp <= update.load_timestamp);
        }
    }
}

} // verus!
