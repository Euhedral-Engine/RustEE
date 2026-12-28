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
        proof_with! { Ghost(false) => (Tracked(producer_seen), Tracked(consumer_seen), _, _) }
        SpscQueue::<u64>::new_with_handles(4)
    };
    let busy_p = {
        proof_with! { Tracked(&mut producer_seen), Tracked(Some(&producer)) }
        queue.try_producer()
    };
    let busy_c = {
        proof_with! { Tracked(&mut consumer_seen), Tracked(Some(&consumer)), Tracked(&mut None) => _ }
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
    let (roles, initial, _pass) = verus_exec_expr! { RoleFlags::with_role_start(false, true, Ghost(head), Ghost(false), Ghost(false), Ghost(false)) };
    let flag = verus_exec_expr! { roles.consumer() };
    proof_decl! {
        let tracked mut right = initial.1.0.get().tracked_unwrap();
        let tracked initial_view = initial.1.1.get();
        let tracked mut view = initial_view.join(seen);
        ThreadView::join_contains(initial_view@, seen@);
        ThreadView::contains_trans(view@, initial_view@, right.required_view());
        ThreadView::contains_trans(view@, seen@, reader@.seen);
        let ghost reader_id = reader.id();
        let tracked lease = ReaderLease::bind(head, flag.id(), right.stamp(), None, reader);
        let tracked enrollment;
    }
    {
        proof_with! { Tracked(&mut right), Tracked(&lease) => Tracked(enrollment) }
        flag.enroll_reader()
    }
    proof_decl! { let ghost release; let tracked _flag_released; }
    {
        proof_with! { Tracked(right), Tracked(&mut view), Tracked(Some(lease)), Tracked(None), Tracked(&mut None) => (Ghost(release), Tracked(_flag_released)) }
        flag.release()
    }
    proof_decl! { let tracked checked_out; let ghost observed; let tracked received; let tracked _writer; let tracked _refusal; }
    let acquired = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(None), Tracked(Some(_pass.borrow())), Tracked(&mut None) => (Tracked(checked_out), Ghost(observed), Tracked(received), Tracked(_writer), Tracked(_refusal)) }
        flag.try_take()
    };
    if acquired {
        proof_decl! { let tracked checked_out = checked_out.tracked_unwrap(); let ghost _released; let tracked _flag_released; }
        {
            proof_with! { Tracked(&checked_out), Tracked(&enrollment) }
            flag.authenticate_reader()
        }
        proof! {
            assert(ReaderLease::reader_id(received) == Some(reader_id));
            assert(received.unwrap().ready_to_return());
            assert(received.unwrap().head() == head);
            assert(view@.contains(received.unwrap().required_view()));
            assert(!received.unwrap().matches(flag.id(), observed.0.load_timestamp));
            if observed.0.load_timestamp == release.timestamp {
                assert(!received.unwrap().matches(flag.id(), release.timestamp));
            }
        }
        proof_with! { Tracked(checked_out), Tracked(&mut view), Tracked(received), Tracked(None), Tracked(&mut None) => (Ghost(_released), Tracked(_flag_released)) }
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
    let (mut flag, _, _, _access) = verus_exec_expr! {
        super::consumer_claim::QueueClaim::initialize(false, Ghost(Some(head)), Ghost(None), Ghost(true))
    };
    let enrollment = verus_exec_expr! {
        flag.prepare_free_reader(Ghost(head), Ghost(None), Tracked(Some(reader)))
    };
    proof_decl! { let tracked enrollment = enrollment.get().tracked_unwrap(); }
    let (acquired, _role, _, _lease, _writer, _, _) = verus_exec_expr! {
        flag.try_acquire(Tracked(&mut view), Tracked(None), Tracked(Some(&enrollment)), Tracked(Some(_access.borrow())), Tracked(&mut None))
    };
    if acquired {
        proof_decl! { let tracked role = _role.get().tracked_unwrap(); }
        verus_exec_expr! { flag.authenticate_reader(Tracked(&role), Tracked(&enrollment)) };
        proof! {
            assert(ReaderLease::reader_id(_lease@) == Some(reader_id));
            assert(_lease@.unwrap().head() == head);
            assert(view@.contains(_lease@.unwrap().required_view()));
        }
        verus_exec_expr! { flag.release(Tracked(role), Tracked(&mut view), _lease, Tracked(None), Tracked(&mut None)) };
    }
}

#[verus_verify]
#[verus_spec(
    with Tracked(state): Tracked<super::WriterState>, Tracked(receiving): Tracked<ViewSeen>
    requires state.valid(), receiving@.contains(state.required_view()),
)]
fn an_acquired_producer_role_receives_the_enrolled_writer_view() {
    use super::WriterLease;
    use super::consumer_claim::QueueClaim;

    proof_decl! { let ghost previous = state; }
    let (flag, initial, initial_view, _) = verus_exec_expr! {
        QueueClaim::initialize(true, Ghost(None), Ghost(Some(state.head())), Ghost(false))
    };
    proof_decl! {
        let tracked role = initial.get().tracked_unwrap();
        let tracked mut releasing = initial_view.get().join(receiving);
        ThreadView::join_contains(initial_view@@, receiving@);
        ThreadView::contains_trans(releasing@, initial_view@@, role@.2);
        ThreadView::contains_trans(releasing@, receiving@, state.required_view());
        let tracked lease = WriterLease::bind(flag.id(), role@.0, state);
    }
    let _enrollment =
        verus_exec_expr! { flag.enroll_initial_held_writer(Tracked(Some((role, lease)))) };
    proof_decl! { let tracked (role, lease, enrollment) = _enrollment.get().tracked_unwrap(); }
    let _released = verus_exec_expr! {
        flag.release(Tracked(role), Tracked(&mut releasing), Tracked(None), Tracked(Some(lease)), Tracked(&mut None))
    };
    proof_decl! {
        let tracked mut acquired_view = ViewSeen::new();
    }
    let (acquired, _right, observed, _reader, received, _, _) = verus_exec_expr! {
        flag.try_acquire(Tracked(&mut acquired_view), Tracked(None), Tracked(Some(&enrollment)), Tracked(None), Tracked(&mut None))
    };
    if acquired {
        proof! {
            let writer = received@.unwrap();
            assert(writer.progress().writer().id() == previous.writer().id());
            assert(writer.progress().head() == previous.head());
            assert(observed@.0.load_message_view.contains(writer.progress().required_view()));
            assert(acquired_view@.contains(writer.progress().required_view()));
            assert(writer.matches(flag.id(), observed@.0.load_timestamp + 1));
            assert(!writer.matches(flag.id(), observed@.0.load_timestamp));

            let tracked lease = received.get().tracked_unwrap();
            let tracked progress = lease.into_progress(flag.id(), observed@.0.load_timestamp + 1);
            assert(progress.valid());
            assert(progress.writer().id() == previous.writer().id());
            assert(acquired_view@.contains(progress.required_view()));
        }
    }
}

#[verus_verify]
#[verus_spec(
    with Tracked(state): Tracked<super::WriterState>, Tracked(initial_view): Tracked<ViewSeen>
    requires state.valid(), initial_view@.contains(state.required_view()),
)]
fn an_initially_free_producer_flag_uses_the_explicit_startup_view() {
    use super::WriterLease;
    use super::consumer_claim::QueueClaim;
    use euhedral_weak_memory::thread_view::ViewAt;

    proof_decl! {
        let ghost previous = state;
        let tracked (parked, mut receiving) = ViewAt::new_incl(state, initial_view);
        ThreadView::contains_trans(receiving@, initial_view@, previous.required_view());
    }
    let (mut flag, _, _, _access) = verus_exec_expr! {
        QueueClaim::initialize(false, Ghost(None), Ghost(Some(previous.head())), Ghost(true))
    };
    let _enrollment = verus_exec_expr! {
        flag.prepare_free_writer(Tracked(Some(parked)))
    };
    proof_decl! {
        let tracked enrollment = _enrollment.get().tracked_unwrap();
        ThreadView::contains_refl(receiving@);
        assert(flag.covers_startup(receiving@));
    }
    let (acquired, _role, observed, _reader, writer, _, _) = verus_exec_expr! {
        flag.try_acquire(Tracked(&mut receiving), Tracked(None), Tracked(Some(&enrollment)), Tracked(None), Tracked(&mut None))
    };
    if acquired {
        proof! {
            assert(WriterLease::writer_id(writer@) == Some(previous.writer().id()));
            let writer = writer@.unwrap();
            assert(writer.progress().head() == previous.head());
            assert(writer.matches(flag.id(), observed@.0.load_timestamp + 1));
            assert(receiving@.contains(writer.progress().required_view()));
        }
    }
}

#[verus_verify]
fn the_growing_core_samples_the_original_tail_and_epoch() {
    use super::core::Core;
    use super::verus::chunk_reuse::capacity_limit;
    use euhedral_weak_memory::atomic_weak::load_relaxed;
    use std::sync::atomic::Ordering;

    proof_decl! {
        capacity_limit();
        let tracked words;
        let tracked producer;
        let tracked producer_seen;
        let tracked slots;
        let tracked first_owner;
        let tracked initial_entry;
        let tracked recycler;
    }
    let core = {
        proof_with! { Ghost(false) => (Tracked(producer), Tracked(producer_seen), _, _, Tracked(slots), _, Tracked(words), Tracked(first_owner), Tracked(initial_entry), Tracked(recycler), _) }
        Core::<u64>::new(4, 0, true, false)
    };
    proof_decl! {
        assert(core.starts_recycler(false, 0, recycler));
        assert(recycler.0@.constant().head_owner == recycler.1.id());
        assert(recycler.0@.constant().tail_owner == recycler.2.id());
        assert(recycler.1.id() != recycler.2.id());
        let tracked (tickets, head, entry, words_seen) = core.into_growing_start_words(words);
        let tracked mut seen = words_seen;
        let ghost before = seen@;
        let ghost sampled;
    }
    let (tail, exhausted) = {
        proof_with! { Tracked(&tickets), Tracked(&mut seen) => Ghost(sampled) }
        core.sp_sample_offer_credit()
    };
    proof! {
        assert(producer.is_some());
        assert(core.growing_first_chunk_matches(slots.0@, first_owner));
        let tracked (marker, waiting) = initial_entry;
        assert(marker.word().loc() == first_owner.entry_location());
        assert(marker.activation() == tickets.active());
        assert(marker.owner() == Some(head.word().loc()));
        assert(marker.valid() && marker.initial_entered() && marker.entry().is_none());
        assert(waiting.id() == core.entry_cache_id() && *waiting.value() == false);
        ThreadView::contains_trans(seen@, before, marker.reset_seen());
        assert(seen@.contains(marker.reset_seen()));
        assert(producer_seen@.contains(producer.unwrap().required_view()));
        assert(!exhausted);
        assert(tickets.positions().tail == 0 && tickets.positions().epoch == tickets.positions().window);
        assert(entry.current_for(tickets) && entry.entered(head));
        assert(sampled.0.order == Ordering::Relaxed && sampled.1.order == Ordering::Relaxed);
        assert(sampled.0.timestamp == tickets.positions().tail_stamp);
        assert(sampled.1.timestamp == tickets.positions().epoch_stamp);
        assert(load_relaxed(tickets.tail_word(), before, sampled.2, tail,
            sampled.0.timestamp, sampled.0.message_view));
        assert(load_relaxed(tickets.epoch_word(), sampled.2, seen@,
            tickets.epoch_word().hist().value(sampled.1.timestamp),
            sampled.1.timestamp, sampled.1.message_view));
        assert(tickets.visible(seen@));
    }
}

#[verus_verify]
fn a_nonzero_recycler_has_the_original_policy_and_both_directions() {
    use super::chunk::TaggedSlot;
    use super::chunk::vacancy::{live_accepts, live_required_view};
    use super::core::Core;
    use super::verus::chunk_reuse::capacity_limit;

    proof_decl! {
        capacity_limit();
        let tracked recycler;
    }
    let core = {
        proof_with! { Ghost(true) => (_, _, _, _, _, _, _, _, _, Tracked(recycler), _) }
        Core::<u64>::new(4, 1, true, false)
    };
    proof! {
        assert(core.starts_recycler(true, 1, recycler));
        let tracked (ring, take, give, _) = recycler;
        let ghost key = ring@.constant();
        assert(key.accepts == live_accepts::<u64, TaggedSlot<u64>>(
            true, core.ring_layout().slots(), core.head_counter().loc()));
        assert(key.required_view == live_required_view::<u64, TaggedSlot<u64>>());
        assert(ring@.namespace() == 1);
        assert(take@.allocating && !give@.allocating);
        assert(take.id() == key.head_owner && give.id() == key.tail_owner);
    }
}

mod multi_producer_epoch;
