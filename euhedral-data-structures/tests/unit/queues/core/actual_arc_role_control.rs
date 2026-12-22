// verus: proven
use super::consumer_reader::{PhysicalReader, ReaderLease};
use super::role_access::RoleFlags;
use super::{SpscQueue, queue::role_types::single_requires_exclusive_ownership};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
use vstd::prelude::*;

#[verus_verify]
fn public_constructor_gives_both_exact_initial_roles() {
    proof_decl! {
        single_requires_exclusive_ownership();
        let tracked mut producer_seen;
        let tracked mut consumer_seen;
    }
    let (queue, producer, consumer) = {
        proof_with! { => (Tracked(producer_seen), Tracked(consumer_seen)) }
        SpscQueue::<u64>::new_with_handles(4)
    };
    let busy_p = {
        proof_with! { Tracked(&mut producer_seen), Tracked(Some(&producer)) }
        queue.try_producer()
    };
    let busy_c = {
        proof_with! { Tracked(&mut consumer_seen), Tracked(Some(&consumer)) }
        queue.try_consumer()
    };
    proof! { assert(busy_p.is_none() && busy_c.is_none()); }
}

#[verus_verify]
#[verus_spec(
    with Ghost(head): Ghost<CellId>, Tracked(reader): Tracked<PhysicalReader>, Tracked(seen): Tracked<ViewSeen>
    requires !reader@.parked, reader@.at_published_head(), seen@.contains(reader@.seen),
)]
fn a_reissued_consumer_right_authenticates_its_enrolled_reader() {
    let (roles, initial) =
        verus_exec_expr! { RoleFlags::with_reader_start(false, true, Ghost(head), Ghost(false)) };
    let flag = verus_exec_expr! { roles.consumer() };
    proof_decl! {
        let tracked mut right = initial.1.0.get().tracked_unwrap();
        let tracked initial_view = initial.1.1.get();
        let tracked mut view = initial_view.join(seen);
        ThreadView::join_contains(initial_view@, seen@);
        ThreadView::contains_trans(view@, initial_view@, right.required_view());
        ThreadView::contains_trans(view@, seen@, reader@.seen);
        let ghost reader_id = reader.id();
        let tracked lease = ReaderLease::bind(head, flag.id(), right.stamp(), reader);
        let tracked enrollment;
    }
    {
        proof_with! { Tracked(&mut right), Tracked(&lease) => Tracked(enrollment) }
        flag.enroll_reader()
    }
    proof_decl! { let ghost release; }
    {
        proof_with! { Tracked(right), Tracked(&mut view), Tracked(Some(lease)) => Ghost(release) }
        flag.release()
    }
    proof_decl! { let tracked checked_out; let ghost observed; let tracked received; }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None) => (Tracked(checked_out), Ghost(observed), Tracked(received)) }
        flag.try_take()
    };
    if acquired {
        proof_decl! { let tracked checked_out = checked_out.tracked_unwrap(); let ghost _released; }
        {
            proof_with! { Tracked(&checked_out), Tracked(&enrollment) }
            flag.authenticate_reader()
        }
        proof! {
            assert(ReaderLease::reader_id(received) == Some(reader_id));
            assert(received.unwrap().at_published_head());
            assert(received.unwrap().head() == head);
            assert(view@.contains(received.unwrap().required_view()));
            assert(!received.unwrap().matches(flag.id(), observed.0.load_timestamp));
            if observed.0.load_timestamp == release.timestamp {
                assert(!received.unwrap().matches(flag.id(), release.timestamp));
            }
        }
        proof_with! { Tracked(checked_out), Tracked(&mut view), Tracked(received) => Ghost(_released) }
        flag.release();
    }
}

#[verus_verify]
#[verus_spec(
    with Ghost(head): Ghost<CellId>, Tracked(reader): Tracked<PhysicalReader>, Tracked(receiving): Tracked<ViewSeen>
    requires !reader@.parked, reader@.at_published_head(), receiving@.contains(reader@.seen),
)]
fn a_fresh_free_flag_hands_its_reader_to_a_covered_receiver() {
    proof_decl! {
        let ghost reader_id = reader.id();
        let tracked mut view = receiving;
    }
    let (mut flag, _, _) = verus_exec_expr! {
        super::consumer_claim::QueueClaim::initialize(false, Ghost(Some(head)), Ghost(true))
    };
    let enrollment = verus_exec_expr! {
        flag.prepare_free_reader(Ghost(head), Tracked(Some(reader)))
    };
    proof_decl! { let tracked enrollment = enrollment.get().tracked_unwrap(); }
    let (acquired, _role, _, _lease) = verus_exec_expr! {
        flag.try_acquire(Tracked(&mut view), Tracked(None), Tracked(Some(&enrollment)))
    };
    if acquired {
        proof_decl! { let tracked role = _role.get().tracked_unwrap(); }
        verus_exec_expr! { flag.authenticate_reader(Tracked(&role), Tracked(&enrollment)) };
        proof! {
            assert(ReaderLease::reader_id(_lease@) == Some(reader_id));
            assert(_lease@.unwrap().head() == head);
            assert(view@.contains(_lease@.unwrap().required_view()));
        }
        verus_exec_expr! { flag.release(Tracked(role), Tracked(&mut view), _lease) };
    }
}
