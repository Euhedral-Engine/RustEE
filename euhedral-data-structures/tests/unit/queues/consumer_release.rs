// verus: proven
//! Checked checkout and release through the actual public consumer handle.

use crate::queues::SpscQueue;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(
    with Tracked(receiving): Tracked<ViewSeen>
    requires queue.consumer_checkout_ready(receiving@),
)]
fn an_issued_single_consumer_can_release_its_exact_role(queue: &SpscQueue<u64>) {
    proof_decl! { let tracked mut view = receiving; }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_consumer()
    };
    if acquired.is_some() {
        let mut handle = acquired.unwrap();
        proof_decl! { let ghost release; }
        {
            proof_with! { Tracked(&mut view) => Ghost(release) }
            handle.release_claim()
        }
        proof! {
            assert(release.order == Ordering::Release);
            assert(handle.carried().is_none() && handle.carried_reader().is_none());
        }
    }
}
