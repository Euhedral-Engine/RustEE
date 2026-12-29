// verus: proven
//! Checked checkout and release through the actual public consumer handle.

mod consumer_peek;
mod consumer_poll;

#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::role_types::{
    multi_permits_shared_ownership, single_requires_exclusive_ownership,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{CompactPointer, MpscQueue, PointerSpscQueue, Queue, Role, Single, SpscQueue};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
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
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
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
        proof_decl! { let ghost release; let tracked _flag_released; }
        {
            proof_with! { Tracked(&mut view), Tracked(&mut None) => (Ghost(release), Tracked(_flag_released)) }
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
    let queue = {
        proof_with! { Ghost(false) => (_, _) }
        SpscQueue::<u64>::new(4)
    };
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
        let ghost actors = startup.attached.unwrap();
        let ghost expected = Some(actors.reader.id());
        let tracked receiving = startup.checkout_seen;
        euhedral_weak_memory::thread_view::ThreadView::contains_refl(receiving@);
        assert(SpscQueue::<u64>::bounded_startup_covers(original, receiving@));
        assert(queue.consumer_checkout_ready(receiving@));
    }
    proof_with! { Tracked(receiving), Ghost(expected) }
    an_issued_single_consumer_can_release_its_exact_role(&queue);
}

#[verus_verify]
fn the_issued_tagged_reader_acquires_its_actual_bounded_front() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        SpscQueue::<u64>::bounded(3)
    };
    proof_decl! {
        let tracked mut view = queue.bounded_checkout_view(3, &startup);
        let ghost startup_view = view@;
    }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    if acquired.is_some() {
        let handle = acquired.unwrap();
        proof_decl! {
            single_requires_exclusive_ownership();
            queue.consumer_binding_fact(&handle);
            queue.bound_free_start_at_core(3, &startup);
            handle.bind_arc();
            handle.bind_custody();
            handle.bind_reader_enrollment();
            handle.can_release_at(view@);
            let ghost actors = startup.attached.unwrap();
            let ghost core = &*handle.arc();
            let ghost protocol = core.tagged_bounded_protocol();
            crate::queues::chunk::empty_slots::tagged_bounded_slots_match(
                protocol, actors.binding@.slot_values(), actors.key@,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            assert(core.retains_slot_values(protocol.slot_values()));
            let tracked role = handle.custody.borrow().tracked_borrow();
            let tracked lease = handle.reader.borrow().tracked_borrow();
            crate::queues::chunk::empty_slots::tagged_parking_id(protocol);
            assert(lease.parking_id().is_none());
            assert(lease.at_published_head());
            let tracked reader = lease.borrow_physical(core.role_fields().consumer_flag().id(), role.stamp());
            assert(queue.consumer_checkout_ready(startup_view));
            assert(startup_view.contains(actors.slots_seen@));
            ThreadView::contains_trans(view@, startup_view, actors.slots_seen@);
            ThreadView::contains_trans(view@, actors.slots_seen@, actors.allocation_seen@);
            let ghost before_read = view@;
            let ghost sample;
        }
        // SAFETY: Checkout supplies the sole reader of this stationary bounded Core.
        let state = unsafe {
            proof_with! { Tracked(role), Tracked(reader), Tracked(&mut view) => Ghost(sample) }
            handle.core.observe_tagged_bounded_front()
        };
        proof! {
            ThreadView::contains_trans(view@, before_read, lease.required_view());
            ThreadView::contains_trans(view@, before_read, role.required_view());
            handle.can_release_at(view@);
            assert(handle.can_release(view@));
            assert(sample.head.read.order == Ordering::Relaxed && sample.slot.read.order == Ordering::Acquire);
            assert(sample.head.head.word().loc() == core.head_counter().loc());
            assert(sample.head.after == sample.slot.before);
            assert(sample.slot.publication matches Some(full) ==> full.word == sample.slot.word
                && full.stamp == sample.slot.read.timestamp && full.message == sample.slot.read.message_view);
            assert(state == crate::queues::queue_utils::EMPTY || state == crate::queues::queue_utils::FULL);
        }
    }
}

#[verus_verify]
#[verus_spec(with Tracked(credit): Tracked<OpenInvariantCredit>)]
fn the_issued_compact_reader_acquires_its_actual_bounded_front<T: CompactPointer>() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; }
    let queue = {
        proof_with! { => Tracked(startup) }
        PointerSpscQueue::<T>::bounded(3)
    };
    proof_decl! {
        let tracked mut view = queue.bounded_checkout_view(3, &startup);
        let ghost startup_view = view@;
    }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    if acquired.is_some() {
        let handle = acquired.unwrap();
        proof! {
            single_requires_exclusive_ownership();
            queue.consumer_binding_fact(&handle);
            queue.bound_free_start_at_core(3, &startup);
            handle.bind_arc();
        }
        let _installed = verus_exec_expr! { handle.core.borrow_compact_bounded_protocol() };
        proof_decl! {
            handle.bind_custody();
            handle.bind_reader_enrollment();
            handle.can_release_at(view@);
            let ghost actors = startup.attached.unwrap();
            let ghost core = &*handle.arc();
            let ghost protocol = core.compact_bounded_protocol();
            crate::queues::chunk::empty_slots::compact_bounded_slots_match(
                protocol, actors.binding@.slot_values(), actors.key@,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            assert(core.retains_slot_values(protocol.slot_values()));
            crate::queues::chunk::empty_slots::compact_parking_id(protocol);
            let tracked role = handle.custody.borrow().tracked_borrow();
            let tracked lease = handle.reader.borrow().tracked_borrow();
            let tracked reader = lease.borrow_physical(core.role_fields().consumer_flag().id(), role.stamp());
            if lease.parking_receipt().is_some() && lease.parking_receipt().unwrap().mark().is_some() {
                let tracked receipt = lease.borrow_parking_receipt();
                assert(Some(receipt.id()) == core.reader_parking_id());
                assert(receipt.matches_reader(*reader, core.role_fields().consumer_flag().id()));
                let ghost mark = receipt.mark().unwrap();
                assert(mark.reader == actors.reader.id());
                assert(reader@.claim == Some(mark.claim));
                assert(reader@.seen == mark.seen && view@.contains(mark.seen));
                _installed.get().agrees_with_idle_start(credit, receipt);
                assert(false);
            }
            assert(reader@.at_published_head());
            assert(queue.consumer_checkout_ready(startup_view));
            assert(startup_view.contains(actors.slots_seen@));
            ThreadView::contains_trans(view@, startup_view, actors.slots_seen@);
            ThreadView::contains_trans(view@, actors.slots_seen@, actors.allocation_seen@);
            let ghost before_read = view@;
            let ghost sample;
        }
        // SAFETY: Checkout supplies the sole reader of this stationary bounded Core.
        let state = unsafe {
            proof_with! { Tracked(role), Tracked(reader), Tracked(&mut view) => Ghost(sample) }
            handle.core.observe_compact_bounded_front()
        };
        proof! {
            ThreadView::contains_trans(view@, before_read, lease.required_view());
            ThreadView::contains_trans(view@, before_read, role.required_view());
            handle.can_release_at(view@);
            assert(handle.can_release(view@));
            assert(sample.head.read.order == Ordering::Relaxed && sample.slot.read.order == Ordering::Acquire);
            assert(sample.head.head.word().loc() == core.head_counter().loc());
            assert(sample.head.after == sample.slot.before);
            assert(sample.slot.publication matches Some(full) ==> full.word == sample.slot.word
                && full.stamp == sample.slot.read.timestamp && full.message == sample.slot.read.message_view);
            assert(state == crate::queues::queue_utils::EMPTY || state == crate::queues::queue_utils::FULL);
        }
    }
}

#[verus_verify]
fn the_initial_compact_reader_keeps_its_receipt_through_adoption_and_reissue<T: CompactPointer>() {
    proof! { assert(3 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked startup; let tracked _producer_view; let tracked mut view; }
    let (queue, _producer, mut handle) = {
        proof_with! { Ghost(false) => (Tracked(_producer_view), Tracked(view), Tracked(startup), _) }
        PointerSpscQueue::<T>::bounded_with_handles(3)
    };
    {
        proof_decl! {
            single_requires_exclusive_ownership();
            queue.consumer_binding_fact(&handle);
            queue.bound_handle_start_at_core(3, &startup, &_producer, &handle);
            handle.bind_arc();
            handle.bind_custody();
            handle.bind_reader_enrollment();
            handle.can_release_at(view@);
            let ghost actors = startup.attached.unwrap();
            let ghost core = &*handle.arc();
            let ghost protocol = core.compact_bounded_protocol();
            crate::queues::chunk::empty_slots::compact_bounded_slots_match(
                protocol, actors.binding@.slot_values(), actors.key@,
                crate::queues::core::assembly::activation::bounded_slot_namespace(),
                actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
            assert(core.retains_slot_values(protocol.slot_values()));
            let tracked role = handle.custody.borrow().tracked_borrow();
            let tracked lease = handle.reader.borrow().tracked_borrow();
            crate::queues::chunk::empty_slots::compact_parking_id(protocol);
            let ghost enrolled = core.reader_parking_id();
            assert(lease.parking_receipt().is_some());
            assert(Some(lease.parking_receipt().unwrap().id()) == enrolled);
            assert(lease.parking_receipt().unwrap().mark().is_none());
            let tracked reader = lease.borrow_physical(core.role_fields().consumer_flag().id(), role.stamp());
            assert(view@.contains(actors.slots_seen@));
            ThreadView::contains_trans(view@, actors.slots_seen@, actors.allocation_seen@);
            let ghost before_read = view@;
            let ghost sample;
        }
        // SAFETY: The constructor supplies the sole reader of this stationary bounded Core.
        let state = unsafe {
            proof_with! { Tracked(role), Tracked(reader), Tracked(&mut view) => Ghost(sample) }
            handle.core.observe_compact_bounded_front()
        };
        proof! {
            ThreadView::contains_trans(view@, before_read, lease.required_view());
            ThreadView::contains_trans(view@, before_read, role.required_view());
            handle.can_release_at(view@);
            assert(handle.can_release(view@));
            assert(sample.head.read.order == Ordering::Relaxed && sample.slot.read.order == Ordering::Acquire);
            assert(sample.head.head.word().loc() == core.head_counter().loc());
            assert(sample.head.after == sample.slot.before);
            assert(sample.slot.publication matches Some(full) ==> full.word == sample.slot.word
                && full.stamp == sample.slot.read.timestamp && full.message == sample.slot.read.message_view);
            assert(state == crate::queues::queue_utils::EMPTY || state == crate::queues::queue_utils::FULL);
        }
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut None) => _ }
        handle.release_claim();
    }
    let reissued = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut None) => _ }
        queue.try_consumer()
    };
    if reissued.is_some() {
        let mut handle = reissued.unwrap();
        proof! {
            queue.consumer_binding_fact(&handle);
            handle.bind_reader_enrollment();
            handle.can_release_at(view@);
            let ghost lease = handle.carried_reader().unwrap();
            assert(lease.parking_receipt().is_some());
            assert(Some(lease.parking_receipt().unwrap().id()) == handle.arc().reader_parking_id());
        }
        proof_with! { Tracked(&mut view), Tracked(&mut None) => _ }
        handle.release_claim();
    }
}

#[verus_verify]
#[verus_spec(
    with Tracked(shared): Tracked<&crate::queues::verus::bounded_physical::PhysicalInvariant<R, E, V>>,
        Tracked(reader): Tracked<&mut crate::queues::consumer_reader::PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>
    requires
        shared.is_bounded(),
        shared.constant().window.matches_core(core),
        old(reader).id() == shared.constant().reader,
        !old(reader)@.parked, !old(reader)@.claimed(), !old(reader)@.taken,
        old(reader)@.ticket == old(reader)@.published + 1,
        old(view)@.contains(old(reader)@.seen),
        crate::queues::verus::sp_credit::represents(next, 2 * old(reader)@.ticket),
    opens_invariants [shared.namespace()]
    no_unwind
)]
fn the_head_release_preserves_earlier_positions_for_the_receiver<
    T,
    S: crate::queues::SlotStorage<T>,
    R: euhedral_weak_memory::thread_view::Objective,
    E: euhedral_weak_memory::thread_view::Objective,
    V,
>(
    core: &crate::queues::core::Core<T, S>,
    next: i64,
) {
    let head = core.head_word();
    proof_decl! {
        let ghost previous_view = view@;
        let ghost ticket = reader@.ticket;
        let ghost commit;
    }
    // SAFETY: The matching reader has cleared the one pending ticket of this core.
    unsafe {
        proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => Ghost(commit) }
        head.sc_commit_bounded_head::<R, E, V>(next);
    }
    proof! {
        let (prior, published, write) = commit;
        assert(prior.valid() && published.valid());
        assert(published.positions() == prior.positions().insert(write.timestamp, 2 * ticket));
        assert(published.positions()[prior.tip()] == prior.positions()[prior.tip()]);
        assert(crate::queues::verus::sp_credit::sees_latest(prior.word(), previous_view, prior.tip()));
        assert(crate::queues::verus::sp_credit::sees_latest(published.word(), view@, published.tip()));
    }
}
