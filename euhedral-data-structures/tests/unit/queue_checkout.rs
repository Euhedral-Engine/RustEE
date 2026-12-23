// verus: proven
//! Role checkout using the queue's public construction contracts.

use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{MpscQueue, Multi, SpmcQueue, SpscQueue};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[verus_verify]
fn a_bounded_spsc_consumer_can_check_out_using_its_startup_view() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        SpscQueue::<u64>::bounded(3)
    };
    proof_decl! { let tracked mut view = queue.bounded_checkout_view(3, &startup); }
    let consumer = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    proof! {
        assert(consumer matches Some(handle) ==> queue.consumer_here(&handle)
            && handle.can_use(view@));
    }
}

#[verus_verify]
fn a_bounded_mpsc_consumer_accepts_an_empty_startup_view() {
    proof! {
        assert(3 < MAX_SIZE) by (compute);
        Multi::permits_shared_ownership();
    }
    proof_decl! { let tracked _startup; }
    let queue = {
        proof_with! { => Tracked(_startup) }
        MpscQueue::<u64>::bounded(3)
    };
    proof_decl! { let tracked mut view = ViewSeen::new(); }
    let consumer = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    proof! {
        assert(consumer matches Some(handle) ==> queue.consumer_here(&handle)
            && handle.can_use(view@));
    }
}

#[verus_verify]
#[verus_spec(with Tracked(receiving): Tracked<ViewSeen>)]
fn a_bounded_spsc_producer_can_check_out_again_after_joining_its_startup_view() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        SpscQueue::<u64>::bounded(3)
    };
    proof_decl! {
        let tracked startup_seen = queue.bounded_producer_checkout_view(3, &startup);
        let tracked mut view = receiving.join(startup_seen);
        ThreadView::join_contains(receiving@, startup_seen@);
        assert(queue.producer_checkout_ready(view@));
    }
    let first = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    proof! { assert(queue.producer_checkout_ready(view@)); }
    if let Some(handle) = first.as_ref() {
        let second = {
            proof_with! { Tracked(&mut view), Tracked(Some(handle)) }
            queue.try_producer()
        };
        proof! {
            assert(second.is_none());
            assert(queue.producer_checkout_ready(view@));
        }
    }
}

#[verus_verify]
#[verus_spec(with Tracked(receiving): Tracked<ViewSeen>)]
fn a_bounded_spmc_producer_can_check_out_from_an_arbitrary_view() {
    proof! {
        assert(3 < MAX_SIZE) by (compute);
        Multi::permits_shared_ownership();
    }
    proof_decl! { let tracked _startup; let tracked mut view = receiving; }
    let queue = {
        proof_with! { => Tracked(_startup) }
        SpmcQueue::<u64>::bounded(3)
    };
    let producer = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_producer()
    };
    proof! {
        assert(producer matches Some(handle) ==> queue.producer_here(&handle) && handle.can_use(view@));
        assert(queue.producer_checkout_ready(view@));
    }
}
