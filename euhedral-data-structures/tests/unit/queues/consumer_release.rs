// verus: proven
//! Checked checkout and release through the actual public consumer handle.

#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{MpscQueue, Queue, Role, Single, SpscQueue};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(
    with Tracked(receiving): Tracked<ViewSeen>
    requires queue.consumer_checkout_ready(receiving@),
)]
fn an_issued_single_consumer_can_release_its_exact_role<P: Role>(queue: &Queue<u64, P, Single>) {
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

#[verus_verify]
fn an_unbounded_constructor_allows_checkout_and_release_from_an_empty_view() {
    let queue = SpscQueue::<u64>::new(4);
    proof_decl! { let tracked view = ViewSeen::new(); }
    proof_with! { Tracked(view) }
    an_issued_single_consumer_can_release_its_exact_role(&queue);
}

#[verus_verify]
fn an_unattached_bounded_constructor_allows_checkout_and_release_from_an_empty_view() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked _start; }
    let queue = {
        proof_with! { => Tracked(_start) }
        MpscQueue::<u64>::bounded(3)
    };
    proof_decl! { let tracked view = ViewSeen::new(); }
    proof_with! { Tracked(view) }
    an_issued_single_consumer_can_release_its_exact_role(&queue);
}
