// verus: proven
//! A public checkout refuses while the actual compact receiver owns the front.

use crate::queues::chunk::bounded_consume::{
    BoundedRead, compact_peek_agrees_with_enqueue, compact_registry_matches_core,
};
use crate::queues::chunk::compact_payload::HeldCompactFront;
use crate::queues::chunk::compact_payload::physical::CompactHistory;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::sealed::Sealed;
use crate::queues::core::Core;
use crate::queues::core::assembly::activation::bounded_slot_namespace;
use crate::queues::core::assembly::bounded_admission::bounded_offer_ready;
use crate::queues::queue::role_types::single_requires_exclusive_ownership;
use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::front_history::read_after_publication;
use crate::queues::{CompactPointer, Consumer, PointerSlot, PointerSpscQueue, Single};
use euhedral_weak_memory::atomic_weak::store_release;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(found =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>,
        Ghost(ordered): Ghost<Option<CompactHistory>>
    requires
        queue.consumer_here(&*old(receiver)), queue.consumer_checkout_ready(old(view)@),
        old(receiver).release_bound(), old(receiver).accessible_at(old(view)@),
        !old(receiver).arc().without_bounded_protocol(),
        old(receiver).arc().compact_bounded_protocol().matches_core(&*old(receiver).arc()),
        old(receiver).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        old(receiver).carried_reader() matches Some(lease) && lease.at_published_head()
            && !lease.physical()@.republished && !lease.physical()@.front_parked
            && lease.physical().id() == old(receiver).arc().compact_bounded_protocol().reader_id()
            && lease.parking_receipt().is_some()
            && lease.parking_id() == PointerSlot::<T>::parking_id(old(receiver).arc().bounded_state()),
        ordered matches Some(send) ==> {
            let core = &*old(receiver).arc();
            let cells = core.compact_bounded_protocol().window_key().cells;
            let initial = old(receiver).carried_reader().unwrap().physical()@;
            let index = (initial.ticket % cells.len() as int) as usize;
            &&& index < cells.len()
            &&& send.after.loc() == cells[index as int]
            &&& send.seen_before.contains(initial.seen)
            &&& old(view)@.contains(send.release.message_view)
            &&& store_release(send.before, send.after, send.seen_before, send.release.message_view,
                send.message.word, send.release.timestamp, send.release.message_view)
        },
    ensures
        queue.consumer_here(&*final(receiver)),
        found == final(receiver).held_front().is_some(),
        ordered.is_some() ==> found,
        !found ==> final(receiver).release_bound(),
        final(view)@.contains(old(view)@),
)]
fn a_busy_checkout_preserves_the_actual_compact_front<T: CompactPointer>(
    queue: &PointerSpscQueue<T>,
    receiver: &mut Consumer<T, Single, PointerSlot<T>>,
) -> bool {
    proof_decl! {
        queue.consumer_binding_fact(receiver);
        queue.consumer_checkout_at(view@);
        let ghost start = view@;
        let ghost prior = receiver.carried_reader().unwrap();
        let ghost core = &*receiver.arc();
        let ghost observed;
    }
    let available = {
        // SAFETY: The receiver owns the only cursor of this exact stationary allocation.
        let item = unsafe {
            proof_with! { Tracked(&mut *view), Tracked(credit) => Ghost(observed) }
            receiver.peek_first_bounded()
        };
        item.is_some()
    };
    proof_decl! {
        queue.consumer_binding_fact(receiver);
        let tracked refused;
        let ghost before_try = view@;
        queue.consumer_checkout_at(before_try);
        let ghost flag = queue.arc().role_fields().consumer_flag();
        if flag.initial_reader_view().is_some() {
            ThreadView::contains_trans(before_try, start, flag.initial_reader_view().unwrap());
        }
        let ghost next = receiver.carried_reader().unwrap();
        assert(next.physical().id() == prior.physical().id());
        assert(next.physical()@.published == prior.physical()@.published);
        assert(next.physical()@.seen == prior.physical()@.seen);
        assert(next.flag() == prior.flag() && next.stamp() == prior.stamp());
        assert(next.head() == prior.head());
        assert(next.parking_id() == prior.parking_id() && next.parking_receipt() == prior.parking_receipt());
        assert(observed.head.at(core.head_counter().loc(), prior.physical()@.published, start, observed.slot.before));
        assert(observed.slot.after == before_try);
        if ordered.is_some() {
            let send = ordered.unwrap();
            ThreadView::contains_trans(observed.slot.before, start, send.release.message_view);
            read_after_publication(observed.slot, core::ptr::null_mut::<u8>(), send.before,
                send.after, send.seen_before, send.release, prior.physical()@.seen);
            assert(available);
        }
        let ghost retained = receiver.held_front();
        if available {
            assert(retained.unwrap().at_core(core, next.physical()));
            retained.unwrap().project_core(core, next.physical());
            let protocol = core.compact_bounded_protocol();
            assert(retained.unwrap().matches(&protocol.slot_values()[observed.slot.index as int], next.physical()));
            assert(retained.unwrap().registry() == core.compact_bounded_protocol().registry_id());
            assert(retained.unwrap().observed(observed.slot));
        } else {
            assert(next.physical()@ == prior.physical()@);
            assert(observed.slot.word == core::ptr::null_mut::<u8>());
            assert(observed.slot.read.timestamp == observed.slot.empty);
        }
        let ghost reader = receiver.carried_reader();
        let ghost role = receiver.carried();
    }
    let denied = {
        proof_with! { Tracked(&mut *view), Tracked(Some(&*receiver)), Tracked(&mut None) => Tracked(refused) }
        queue.try_consumer()
    };
    proof! {
        queue.consumer_refused_is(&refused.unwrap(), before_try, view@);
        assert(refused.is_some() && refused.unwrap().attempted(before_try, view@));
        assert(refused.unwrap().flag() == flag.id() && refused.unwrap().cell() == flag.loc());
        assert(denied.is_none());
        assert(receiver.held_front() == retained);
        assert(receiver.carried_reader() == reader && receiver.carried() == role);
        ThreadView::contains_trans(view@, before_try, start);
    }
    available
}

#[verus_verify]
#[verus_spec(
    with Tracked(credit): Tracked<OpenInvariantCredit>
    requires 1 <= capacity < MAX_SIZE,
)]
fn the_next_consumer_polls_the_peeked_publication_after_release<T: CompactPointer>(
    item: T,
    capacity: usize,
    hand_back_without_resuming: bool,
) {
    proof_decl! { let tracked mut sending; let tracked receiving; let tracked start; }
    let (mut queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(sending), Tracked(receiving), Tracked(start), _) }
        PointerSpscQueue::<T>::bounded_with_handles(capacity)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        producer.can_release_at(sending@);
        consumer.can_release_at(receiving@);
        queue.bound_handle_start_at_core(capacity as u64, &start, &producer, &consumer);
        let ghost actors = start.attached.unwrap();
        let ghost core = &*consumer.arc();
        crate::queues::chunk::empty_slots::compact_parking_id::<T>(core.compact_bounded_protocol());
        assert(core.reader_matches_start(start, consumer.carried_reader()));
        assert(consumer.carried_reader().unwrap().parking_receipt().is_some());
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(
            core.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
            bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        let ghost reader = consumer.carried_reader().unwrap().physical();
        let ghost receiving_start = receiving@;
        let ghost sending_start = sending@;
        sending = sending.join(start.words_seen).join(start.allocation_seen).join(start.checkout_seen);
        let ghost before = sending@;
        let ghost role = producer.carried().unwrap();
        ThreadView::contains_trans(before, sending_start, role.required_view());
        assert(bounded_offer_ready(&*producer.arc(), actors, role, before));
        assert(PointerSlot::<T>::matches_reader(core, reader));
        let ghost credit_and_write;
        let ghost published;
        let tracked enqueued;
    }
    // SAFETY: The producer holds this bounded queue's original writer.
    let offered = unsafe {
        proof_with! {
            Ghost(actors), Tracked(&start), Tracked(&mut sending)
                => (_, Ghost(credit_and_write), Ghost(published), Tracked(enqueued))
        }
        producer.offer_bounded_checked(item)
    };
    proof_decl! {
        assert(offered == Ok(()));
        let tracked enqueued = enqueued.tracked_unwrap();
        let ghost write = credit_and_write.1.unwrap();
        let ghost history = write.publication.history();
        let tracked mut view = sending.join(receiving);
        let ghost peek_start = view@;
        ThreadView::contains_trans(peek_start, receiving_start, actors.slots_seen@);
        ThreadView::contains_trans(peek_start, actors.slots_seen@, actors.allocation_seen@);
        ThreadView::contains_trans(peek_start, sending@, published);
        assert(published == write.tail.message_view);
        ThreadView::contains_trans(peek_start, published, history.release.message_view);
        consumer.can_release_at(peek_start);
        let ghost observed;
        let ghost borrowed_value;
    }
    // SAFETY: The consumer owns this exact stationary allocation's enrolled reader.
    let borrowed = {
        let peeked = unsafe {
            proof_with! { Tracked(&mut view), Tracked(credit) => Ghost(observed) }
            consumer.peek_first_bounded()
        };
        proof! {
            borrowed_value = if let Some(value) = peeked { Some(*value) } else { None };
        }
        peeked.is_some()
    };
    proof! {
        let ghost front = observed.slot;
        assert(front.point.loc() == history.after.loc());
        ThreadView::contains_trans(write.before_publish, before, reader@.seen);
        ThreadView::contains_trans(history.seen_before, write.before_publish, reader@.seen);
        ThreadView::contains_trans(front.before, peek_start, history.release.message_view);
        read_after_publication(front, core::ptr::null_mut::<u8>(), history.before, history.after,
            history.seen_before, history.release, reader@.seen);
        assert(borrowed);
    }
    let _held = verus_exec_expr! { consumer.borrow_held_compact_front() };
    proof! {
        let ghost sent = PointerSlot::<T>::enqueued(enqueued);
        let ghost front = observed.slot;
        let tracked held = _held.get();
        compact_registry_matches_core(core);
        assert(held.registry() == sent.registry);
        assert(front.ticket == sent.ticket);
        compact_peek_agrees_with_enqueue(held, &enqueued, front);
        assert(borrowed_value == Some(item));
        assert(front.point.loc() == sent.cell);
        assert(front.read.timestamp == history.release.timestamp);
        assert(front.read.message_view == sent.message.message && front.word == sent.message.word);
    }
    proof_decl! {
        queue.consumer_checkout_at(view@);
        assert(queue.shared_checkout());
        // The producer and consumer retain their Arcs throughout this exclusive Queue borrow.
        let tracked mut exclusive = Some(queue.checkout.borrow_mut().tracked_take());
        let ghost released;
        let tracked receipt;
        let ghost before = view@;
        let ghost prior = consumer.carried_reader().unwrap();
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut exclusive) => (Ghost(released), Tracked(receipt)) }
        consumer.release_claim()
    }
    proof_decl! {
        assert(consumer.carried().is_none() && consumer.carried_reader().is_none());
        assert(consumer.held_front().is_none());
        assert(receipt.parked().unwrap().ticket == observed.slot.ticket);
        let ghost after = view@;
        let ghost first = exclusive.unwrap();
        ThreadView::contains_refl(view@);
        queue.reserved_checkout_is(first, view@);
        assert(queue.reserved_checkout(first, view@));
    }
    let taken = {
        proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut exclusive) => _ }
        queue.try_consumer()
    };
    proof! { assert(taken.is_some()); }
    let mut next = taken.unwrap();
    proof_decl! {
        queue.consumer_binding_fact(&next);
        next.can_release_at(view@);
        next.bind_reader_enrollment();
        next.carries_ready_reader_is();
        next.bind_custody();
        let ghost lease = next.carried_reader().unwrap();
        queue.took_reservation_is(first, exclusive.unwrap(), &next);
        assert(next.carried().unwrap().stamp() == released.timestamp + 1);
        let tracked right = next.custody.borrow().tracked_borrow();
        right.received_release(&core.role_fields().consumer_flag(), next.carried_reader(), &receipt);
        assert(lease.physical().id() == prior.physical().id());
        assert(lease.physical()@.claim == prior.physical()@.claim);
        assert(lease.physical()@.published == observed.slot.ticket);
    }
    if hand_back_without_resuming {
        proof_decl! {
            assert(next.held_front().is_none() && next.droppable(view@));
            let ghost forwarded;
            let tracked returned;
            let ghost first_checkout = view@;
        }
        {
            proof_with! { Tracked(&mut view), Tracked(&mut exclusive) => (Ghost(forwarded), Tracked(returned)) }
            next.release_claim()
        }
        proof_decl! {
            assert(returned.parked() == receipt.parked());
            ThreadView::contains_trans(view@, first_checkout, after);
            let ghost second_release = view@;
            let ghost second = exclusive.unwrap();
            ThreadView::contains_refl(view@);
            queue.reserved_checkout_is(second, view@);
            assert(queue.reserved_checkout(second, view@));
        }
        let again = {
            proof_with! { Tracked(&mut view), Tracked(None), Tracked(&mut exclusive) => _ }
            queue.try_consumer()
        };
        proof! { assert(again.is_some()); }
        next = again.unwrap();
        proof! {
            queue.consumer_binding_fact(&next);
            next.can_release_at(view@);
            next.bind_reader_enrollment();
            next.carries_ready_reader_is();
            next.bind_custody();
            queue.took_reservation_is(second, exclusive.unwrap(), &next);
            assert(next.carried().unwrap().stamp() == forwarded.timestamp + 1);
            let tracked right = next.custody.borrow().tracked_borrow();
            right.received_release(&core.role_fields().consumer_flag(), next.carried_reader(), &returned);
            let lease = next.carried_reader().unwrap();
            assert(lease.physical().id() == prior.physical().id());
            assert(lease.physical()@.claim == prior.physical()@.claim);
            assert(lease.physical()@.published == observed.slot.ticket);
            ThreadView::contains_trans(view@, second_release, after);
        }
    }
    proof_decl! {
        *queue.checkout.borrow_mut() = exclusive;
        assert(queue.shared_checkout());
        let tracked take = create_open_invariant_credit();
        let tracked reissue = create_open_invariant_credit();
    }
    // SAFETY: Checkout transfers this stationary core's sole enrolled reader.
    unsafe {
        proof_with! { Tracked(&view), Tracked(take), Tracked(reissue) }
        next.resume_front_checked()
    }
    proof_decl! {
        assert(next.held_front().is_some());
        assert(next.carried_reader().unwrap().physical()@.claim == prior.physical()@.claim);
        let ghost ready = next.held_front();
        let tracked consume = Some(create_open_invariant_credit());
        let tracked evidence;
        ThreadView::contains_trans(view@, after, before);
        ThreadView::contains_trans(view@, before, actors.allocation_seen@);
    }
    // SAFETY: Resume returned the same reader, with any parked front now on loan.
    let result = unsafe {
        proof_with! { Tracked(&mut view), Tracked(consume) => Tracked(evidence) }
        next.poll_bounded_checked()
    };
    proof! {
        let ghost claim = PointerSlot::<T>::claimed(evidence).unwrap();
        let ghost sent = PointerSlot::<T>::enqueued(enqueued);
        compact_registry_matches_core(core);
        assert(claim.registry == sent.registry && claim.ticket == sent.ticket);
        PointerSlot::<T>::agree_with_enqueue(&evidence, &enqueued);
        assert(result == borrowed_value && result == Some(item));
        assert(ready.unwrap().item() == item);
        assert(claim.cell == observed.slot.point.loc());
        assert(claim.message.stamp == observed.slot.read.timestamp);
        assert(next.carried_reader().unwrap().physical()@.published == sent.ticket + 1);
        assert(next.held_front().is_none() && next.droppable(view@));
        assert(queue.producer_here(&producer));
    }
}

#[verus_verify]
#[verus_spec(with Tracked(credit): Tracked<OpenInvariantCredit>, Tracked(poll_credit): Tracked<OpenInvariantCredit>)]
fn the_held_compact_front_is_polled_once_after_two_peeks<T: CompactPointer>(item: T) {
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut sending; let tracked receiving; let tracked start; }
    let (queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(sending), Tracked(receiving), Tracked(start), _) }
        PointerSpscQueue::<T>::bounded_with_handles(1)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        producer.can_release_at(sending@);
        consumer.can_release_at(receiving@);
        queue.bound_handle_start_at_core(1, &start, &producer, &consumer);
        let ghost actors = start.attached.unwrap();
        let ghost core = &*consumer.arc();
        crate::queues::chunk::empty_slots::compact_parking_id::<T>(core.compact_bounded_protocol());
        assert(core.reader_matches_start(start, consumer.carried_reader()));
        assert(consumer.carried_reader().unwrap().parking_receipt().is_some());
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(
            core.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
            bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        let ghost reader = consumer.carried_reader().unwrap().physical();
        let ghost receiving_start = receiving@;
        let ghost sending_start = sending@;
        sending = sending.join(start.words_seen).join(start.allocation_seen).join(start.checkout_seen);
        let ghost before = sending@;
        let ghost role = producer.carried().unwrap();
        ThreadView::contains_trans(before, sending_start, role.required_view());
        assert(bounded_offer_ready(&*producer.arc(), actors, role, before));
        assert(PointerSlot::<T>::matches_reader(core, reader));
        let ghost credit_and_write;
        let ghost published;
        let tracked enqueued;
    }
    // SAFETY: The producer holds this bounded queue's original writer.
    let offered = unsafe {
        proof_with! {
            Ghost(actors), Tracked(&start), Tracked(&mut sending)
                => (_, Ghost(credit_and_write), Ghost(published), Tracked(enqueued))
        }
        producer.offer_bounded_checked(item)
    };
    proof_decl! {
        assert(offered == Ok(()));
        let tracked enqueued = enqueued.tracked_unwrap();
        let ghost write = credit_and_write.1.unwrap();
        let ghost history = write.publication.history();
        let tracked mut view = sending.join(receiving);
        let ghost peek_start = view@;
        ThreadView::contains_trans(peek_start, receiving_start, actors.slots_seen@);
        ThreadView::contains_trans(peek_start, actors.slots_seen@, actors.allocation_seen@);
        ThreadView::contains_trans(peek_start, sending@, published);
        assert(published == write.tail.message_view);
        ThreadView::contains_trans(peek_start, published, history.release.message_view);
        consumer.can_release_at(peek_start);
        let ghost observed;
        let ghost borrowed_value;
    }
    // SAFETY: The consumer owns this exact stationary allocation's enrolled reader.
    let borrowed = {
        let peeked = unsafe {
            proof_with! { Tracked(&mut view), Tracked(credit) => Ghost(observed) }
            consumer.peek_first_bounded()
        };
        proof! {
            borrowed_value = if let Some(value) = peeked { Some(*value) } else { None };
        }
        peeked.is_some()
    };
    proof! {
        let ghost front = observed.slot;
        assert(front.point.loc() == history.after.loc());
        ThreadView::contains_trans(write.before_publish, before, reader@.seen);
        ThreadView::contains_trans(history.seen_before, write.before_publish, reader@.seen);
        ThreadView::contains_trans(front.before, peek_start, history.release.message_view);
        read_after_publication(front, core::ptr::null_mut::<u8>(), history.before, history.after,
            history.seen_before, history.release, reader@.seen);
        assert(borrowed);
    }
    proof_decl! {
        let ghost sent = PointerSlot::<T>::enqueued(enqueued);
        let ghost first = observed;
        let ghost second;
        let ghost view_first = view@;
        consumer.can_release_at(view_first);
    }
    // SAFETY: The consumer holds the front and the lease of its own reader.
    {
        let _again = unsafe {
            proof_with! { Tracked(&mut view) => Ghost(second) }
            consumer.peek_again_bounded()
        };
    }
    let _held = verus_exec_expr! { consumer.borrow_held_compact_front() };
    proof! {
        let tracked held = _held.get();
        compact_registry_matches_core(core);
        assert(first.slot.ticket == sent.ticket && second.slot.ticket == sent.ticket);
        compact_peek_agrees_with_enqueue(held, &enqueued, first.slot);
        compact_peek_agrees_with_enqueue(held, &enqueued, second.slot);
        assert(second.slot.word == first.slot.word && second.slot.read.timestamp == first.slot.read.timestamp);
        assert(second.slot.point.loc() == first.slot.point.loc() && second.slot.index == first.slot.index);
        assert(held.item() == item && borrowed_value == Some(item));
    }
    proof_decl! {
        let ghost view_second = view@;
        let tracked polled_evidence;
        let ghost held_at_poll = consumer.held_front();
    }
    // SAFETY: The consumer holds the front and the lease of its own reader.
    let polled = unsafe {
        proof_with! { Tracked(&mut view), Tracked(Some(poll_credit)) => Tracked(polled_evidence) }
        consumer.poll_bounded_checked()
    };
    proof_decl! {
        assert(polled == PointerSlot::<T>::held_item(held_at_poll.unwrap()));
        assert(polled == Some(item));
        assert(consumer.held_front().is_none() && consumer.release_bound());
        let ghost first_poll = PointerSlot::<T>::observation(polled_evidence);
        let tracked next_evidence;
    }
    // SAFETY: The front is gone, so the next poll is an ordinary one.
    let next = unsafe {
        proof_with! { Tracked(&mut view), Tracked(None) => Tracked(next_evidence) }
        consumer.poll_bounded_checked()
    };
    proof! {
        let ghost next_poll = PointerSlot::<T>::observation(next_evidence);
        assert(next_poll.slot.ticket == first_poll.slot.ticket + 1);
    }
}

#[verus_verify]
#[verus_spec(with Tracked(credit): Tracked<OpenInvariantCredit>, Tracked(poll_credit): Tracked<OpenInvariantCredit>)]
fn a_handle_holding_a_compact_front_is_released_after_peeks_and_a_poll<T: CompactPointer>(
    item: T,
    again: bool,
    poll: bool,
) {
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! { let tracked mut sending; let tracked receiving; let tracked start; }
    let (queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(sending), Tracked(receiving), Tracked(start), _) }
        PointerSpscQueue::<T>::bounded_with_handles(1)
    };
    proof_decl! {
        single_requires_exclusive_ownership();
        producer.can_release_at(sending@);
        consumer.can_release_at(receiving@);
        queue.bound_handle_start_at_core(1, &start, &producer, &consumer);
        let ghost actors = start.attached.unwrap();
        let ghost core = &*consumer.arc();
        crate::queues::chunk::empty_slots::compact_parking_id::<T>(core.compact_bounded_protocol());
        assert(core.reader_matches_start(start, consumer.carried_reader()));
        assert(consumer.carried_reader().unwrap().parking_receipt().is_some());
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(
            core.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
            bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        core.bind_original_slots(actors.binding@.pointer(), actors.binding@.slot_values());
        let ghost reader = consumer.carried_reader().unwrap().physical();
        let ghost receiving_start = receiving@;
        let ghost sending_start = sending@;
        sending = sending.join(start.words_seen).join(start.allocation_seen).join(start.checkout_seen);
        let ghost before = sending@;
        let ghost role = producer.carried().unwrap();
        ThreadView::contains_trans(before, sending_start, role.required_view());
        assert(bounded_offer_ready(&*producer.arc(), actors, role, before));
        assert(PointerSlot::<T>::matches_reader(core, reader));
        let ghost credit_and_write;
        let ghost published;
        let tracked enqueued;
    }
    // SAFETY: The producer holds this bounded queue's original writer.
    let offered = unsafe {
        proof_with! {
            Ghost(actors), Tracked(&start), Tracked(&mut sending)
                => (_, Ghost(credit_and_write), Ghost(published), Tracked(enqueued))
        }
        producer.offer_bounded_checked(item)
    };
    proof_decl! {
        assert(offered == Ok(()));
        let tracked enqueued = enqueued.tracked_unwrap();
        let ghost write = credit_and_write.1.unwrap();
        let ghost history = write.publication.history();
        let tracked mut view = sending.join(receiving);
        let ghost peek_start = view@;
        ThreadView::contains_trans(peek_start, receiving_start, actors.slots_seen@);
        ThreadView::contains_trans(peek_start, actors.slots_seen@, actors.allocation_seen@);
        ThreadView::contains_trans(peek_start, sending@, published);
        assert(published == write.tail.message_view);
        ThreadView::contains_trans(peek_start, published, history.release.message_view);
        consumer.can_release_at(peek_start);
        let ghost observed;
        let ghost borrowed_value;
        let ghost _second;
    }
    // SAFETY: The consumer owns this exact stationary allocation's enrolled reader.
    let borrowed = {
        let peeked = unsafe {
            proof_with! { Tracked(&mut view), Tracked(credit) => Ghost(observed) }
            consumer.peek_first_bounded()
        };
        proof! {
            borrowed_value = if let Some(value) = peeked { Some(*value) } else { None };
        }
        peeked.is_some()
    };
    proof! {
        let ghost front = observed.slot;
        assert(front.point.loc() == history.after.loc());
        ThreadView::contains_trans(write.before_publish, before, reader@.seen);
        ThreadView::contains_trans(history.seen_before, write.before_publish, reader@.seen);
        ThreadView::contains_trans(front.before, peek_start, history.release.message_view);
        read_after_publication(front, core::ptr::null_mut::<u8>(), history.before, history.after,
            history.seen_before, history.release, reader@.seen);
        assert(borrowed);
    }
    proof_decl! {
        consumer.can_release_at(view@);
    }
    if again {
        // SAFETY: The consumer holds the front and the lease of its own reader.
        let _again = unsafe {
            proof_with! { Tracked(&mut view) => Ghost(_second) }
            consumer.peek_again_bounded()
        };
    }
    if poll {
        proof_decl! { let tracked _polled_evidence; }
        // SAFETY: The consumer holds the front and the lease of its own reader.
        let _polled = unsafe {
            proof_with! { Tracked(&mut view), Tracked(Some(poll_credit)) => Tracked(_polled_evidence) }
            consumer.poll_bounded_checked()
        };
    }
    proof_decl! {
        let ghost released;
        let tracked _flag_released;
    }
    // The handle is droppable after each of the four sequences, whatever came last.
    {
        proof_with! { Tracked(&mut view), Tracked(&mut None) => (Ghost(released), Tracked(_flag_released)) }
        consumer.release_claim()
    }
    proof! {
        assert(consumer.carried().is_none() && consumer.carried_reader().is_none());
        assert(consumer.held_front().is_none());
    }
}

verus! {

broadcast use group_thread_view_axioms;

proof fn an_equal_capacity_core_cannot_authenticate_a_foreign_front<T: CompactPointer>(
    original: &Core<T, PointerSlot<T>>, other: &Core<T, PointerSlot<T>>,
    held: HeldCompactFront<T>, reader: PhysicalReader,
)
    requires
        held.at_core(original, reader), !other.without_bounded_protocol(),
        other.compact_bounded_protocol().matches_core(other),
        other.bounded_capacity() == original.bounded_capacity(),
        other.head_counter().loc() != original.head_counter().loc(),
        other.compact_bounded_protocol().registry_id() != original.compact_bounded_protocol().registry_id(),
    ensures !held.at_core(other, reader),
{
    held.project_core(original, reader);
    if held.at_core(other, reader) {
        held.project_core(other, reader);
        assert(false);
    }
}

} // verus!
