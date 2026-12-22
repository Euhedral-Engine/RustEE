// verus: proven
//! Checked checkout and release through the actual public consumer handle.

#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::role_types::{
    multi_permits_shared_ownership, single_requires_exclusive_ownership,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{MpscQueue, Queue, Role, Single, SpscQueue};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[verus_verify]
#[verus_spec(
    with Tracked(receiving): Tracked<ViewSeen>, Ghost(expected): Ghost<Option<Loc>>
    requires
        queue.consumer_checkout_ready(receiving@),
        expected matches Some(id) ==> queue.arc().reader_enrolled(id),
)]
fn an_issued_single_consumer_can_release_its_exact_role<P: Role>(queue: &Queue<u64, P, Single>) {
    proof_decl! { let tracked mut view = receiving; }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(None) }
        queue.try_consumer()
    };
    if acquired.is_some() {
        let mut handle = acquired.unwrap();
        proof! {
            handle.bind_reader_enrollment();
            queue.consumer_binding_fact(&handle);
            if expected.is_some() {
                assert(ReaderLease::reader_id(handle.carried_reader()) == expected);
            }
        }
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
    proof_with! { Tracked(view), Ghost(None) }
    an_issued_single_consumer_can_release_its_exact_role(&queue);
}

#[verus_verify]
fn an_unattached_bounded_constructor_allows_checkout_and_release_from_an_empty_view() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        MpscQueue::<u64>::bounded(3)
    };
    proof_decl! {
        multi_permits_shared_ownership();
        single_requires_exclusive_ownership();
        queue.bound_free_start_at_core(3, &startup);
        let tracked view = ViewSeen::new();
        assert(MpscQueue::<u64>::bounded_startup_covers(startup, view@));
        assert(queue.consumer_checkout_ready(view@));
    }
    proof_with! { Tracked(view), Ghost(None) }
    an_issued_single_consumer_can_release_its_exact_role(&queue);
}

#[verus_verify]
fn a_bounded_constructor_releases_checkout_after_covering_the_initial_reader() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        SpscQueue::<u64>::bounded(3)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        queue.bound_free_start_at_core(3, &startup);
        let ghost original = startup;
        let tracked actors = startup.attached.tracked_unwrap();
        let ghost expected = Some(actors.reader.id());
        let tracked receiving = actors.slots_seen;
        euhedral_weak_memory::thread_view::ThreadView::contains_refl(receiving@);
        assert(SpscQueue::<u64>::bounded_startup_covers(original, receiving@));
        assert(queue.consumer_checkout_ready(receiving@));
    }
    proof_with! { Tracked(receiving), Ghost(expected) }
    an_issued_single_consumer_can_release_its_exact_role(&queue);
}
