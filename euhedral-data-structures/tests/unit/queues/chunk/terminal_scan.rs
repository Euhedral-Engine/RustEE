// verus: proven
//! Checks installation and single-pass cleanup of both physical terminal packets.

#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use crate::queues::chunk::bounded_consume::BoundedRead;
use crate::queues::chunk::bounded_consume::receipt::compact_offer;
use crate::queues::chunk::boxed_storage::bounded_poll_types::CompactEnqueueEvidence;
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::compact_payload::physical::packed_item;
use crate::queues::chunk::empty_slots::sealed::{self, Sealed};
use crate::queues::chunk::empty_slots::{compact_reader_parking, tagged_reader_parking};
use crate::queues::chunk::retirement::packet::{
    CompactKey, TaggedKey, compact_key, prepare_complete, tagged_key,
};
use crate::queues::chunk::retirement::slots::{pack_compact, pack_tagged};
use crate::queues::chunk::retirement_bounded::{BoundedFinal, withdraw_front};
use crate::queues::chunk::retirement_single_chain as single_chain;
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::consumer_claim::teardown::FreeRoles;
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::core::assembly::RawUnifiedActiveFront;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
use crate::queues::verus::bounded_physical::{PhysicalInterval, PhysicalParts, PhysicalReader};
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::bounded_spsc::Window;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::InvariantPredicate;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
use vstd::resource::Loc;

#[verus_verify]
#[verus_spec(
    with Ghost(binding): Ghost<FirstChunkBinding<T, TaggedSlot<T>>>,
        Ghost(key): Ghost<TaggedKey<T>>,
        Tracked(parts): Tracked<PhysicalParts<tagged::PublicationParts<T>, tagged::Vacancy<T>, u8>>,
        Tracked(reader): Tracked<PhysicalReader>, Tracked(view): Tracked<ViewSeen>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(chunk).terminal_empty(),
        old(chunk).slot_values() == binding.slot_values(), tagged_key(binding.slot_values(), key),
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, !reader@.claimed(),
        !reader@.taken, !reader@.front_parked,
        Window::from_parts(parts.0).reservation().is_none(),
        view@.contains(key.initial), view@.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> view@.contains(parts.1.1.0@[i].1.message),
    ensures
        final(chunk).terminal_empty(),
        dropped@.dom() == Window::from_parts(parts.0).rights.dom(),
        forall |t: int| #[trigger] dropped@.contains_key(t)
            ==> dropped@[t].value() == Window::from_parts(parts.0).rights[t].0.0.value().value(),
    opens_invariants any
    no_unwind
)]
fn cleanup_tagged_chunk<T>(chunk: &mut Chunk<T, TaggedSlot<T>>) {
    proof_decl! {
        let tracked state = prepare_complete(key, parts, reader, view@);
        assert(chunk.slot_values().len() == key.window.cells.len());
        assert(key.window.cells.len() <= usize::MAX);
        let tracked terminal = pack_tagged(chunk.slot_values(), key, state, view@);
        let tracked dropped: Map<int, Dropped<T>>;
    }
    verus_exec_expr! { chunk.install_terminal(Tracked(terminal), Tracked(view)) };
    {
        proof_with! { => Tracked(dropped) }
        chunk.drop_slots();
    }
    proof_with! { |= Tracked(dropped) }
    ()
}

#[verus_verify]
#[verus_spec(
    with Ghost(binding): Ghost<FirstChunkBinding<T, PointerSlot<T>>>,
        Ghost(key): Ghost<CompactKey<T>>,
        Tracked(parts): Tracked<PhysicalParts<compact::PublicationParts<T>, (), *mut u8>>,
        Tracked(reader): Tracked<PhysicalReader>, Tracked(view): Tracked<ViewSeen>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(chunk).terminal_empty(),
        old(chunk).slot_values() == binding.slot_values(), compact_key(binding.slot_values(), key),
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, !reader@.claimed(),
        !reader@.taken, !reader@.front_parked,
        Window::from_parts(parts.0).reservation().is_none(),
        view@.contains(key.initial), view@.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> view@.contains(parts.1.1.0@[i].1.message),
    ensures
        final(chunk).terminal_empty(),
        dropped@.dom() == Window::from_parts(parts.0).rights.dom(),
        forall |t: int| #[trigger] dropped@.contains_key(t)
            ==> dropped@[t].value() == packed_item(Window::from_parts(parts.0).rights[t].0),
    opens_invariants any
    no_unwind
)]
fn cleanup_compact_chunk<T: CompactPointer>(chunk: &mut Chunk<T, PointerSlot<T>>) {
    proof_decl! {
        let tracked state = prepare_complete(key, parts, reader, view@);
        assert(chunk.slot_values().len() == key.window.cells.len());
        assert(key.window.cells.len() <= usize::MAX);
        let tracked terminal = pack_compact(chunk.slot_values(), key, state, view@, None);
        let tracked dropped: Map<int, Dropped<T>>;
    }
    verus_exec_expr! { chunk.install_terminal(Tracked(terminal), Tracked(view)) };
    {
        proof_with! { => Tracked(dropped) }
        chunk.drop_slots();
    }
    proof_with! { |= Tracked(dropped) }
    ()
}

/// From the state a quiescent bounded queue is left in, through the quiescent slot state, the covering view and the
/// terminal packet, to the single scan: the scanned items are the tickets from the reader's ticket to the writer's end.
#[verus_verify]
#[verus_spec(
    with Ghost(slots): Ghost<Seq<TaggedSlot<T>>>,
        Tracked(protocol): Tracked<<TaggedSlot<T> as Sealed>::BoundedProtocol>,
        Ghost(key): Ghost<BoundedKey>, Ghost(namespace): Ghost<int>,
        Ghost(reader_id): Ghost<Loc>, Ghost(writer_id): Ghost<Loc>, Ghost(initial): Ghost<ThreadView>,
        Tracked(writer): Tracked<PhysicalWriter>, Tracked(reader): Tracked<Option<PhysicalReader>>,
        Tracked(receipt): Tracked<Option<ParkedReceipt>>, Tracked(view): Tracked<ViewSeen>,
        Tracked(offered): Tracked<&<TaggedSlot<T> as Sealed>::Offered>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(chunk).terminal_empty(), old(chunk).slot_values() == slots, slots.len() <= usize::MAX,
        TaggedSlot::<T>::bounded_slots_match(protocol, slots, key, namespace, reader_id, writer_id, initial),
        writer.id() == writer_id, !writer@.reserved,
        reader matches Some(r) ==> r.id() == reader_id && !r@.claimed() && !r@.parked && !r@.taken && !r@.front_parked,
        receipt matches Some(c) ==> {
            &&& reader.is_none()
            &&& c.id() == protocol.reader_parking_id()
            &&& c.mark() matches Some(m) && m.reader == reader_id && !m.progress.claimed()
                && !m.progress.taken && !m.progress.front_parked
        },
        receipt.is_none() ==> reader.is_some(),
        view@.contains(writer@.seen),
        view@.contains(match receipt {
            Some(c) => c.mark().unwrap().progress.seen,
            None => reader.unwrap()@.seen,
        }),
        TaggedSlot::<T>::offered_registry(*offered) == TaggedSlot::<T>::protocol_registry(protocol),
        (match receipt {
            Some(c) => c.mark().unwrap().progress.ticket,
            None => reader.unwrap()@.ticket,
        }) <= TaggedSlot::<T>::offered_ticket(*offered) < writer@.end,
    ensures
        final(chunk).terminal_empty(),
        dropped@.contains_key(TaggedSlot::<T>::offered_ticket(*offered)),
        dropped@[TaggedSlot::<T>::offered_ticket(*offered)].value() == TaggedSlot::<T>::offered_item(*offered),
        forall |t: int| #[trigger] dropped@.contains_key(t) <==> (match receipt {
            Some(c) => c.mark().unwrap().progress.ticket,
            None => reader.unwrap()@.ticket,
        }) <= t < writer@.end,
    opens_invariants any
    no_unwind
)]
fn scan_quiescent_tagged<T>(chunk: &mut Chunk<T, TaggedSlot<T>>) {
    proof_decl! {
        tagged_reader_parking::<T>(protocol);
        sealed::quiescent_inputs(writer, reader, receipt, protocol.reader_parking_id(), reader_id);
        let tracked quiescent = TaggedSlot::<T>::quiesce_slots(
            protocol, slots, key, namespace, reader_id, writer_id, initial, writer, reader, receipt);
        TaggedSlot::<T>::quiescent_offered_is_item(&quiescent, offered);
        TaggedSlot::<T>::quiescent_covered_from_views(quiescent, view@);
        TaggedSlot::<T>::quiescent_items_cover_window(quiescent);
        let tracked terminal = TaggedSlot::<T>::terminal_of_quiescent(quiescent, view@);
        let tracked dropped: Map<int, Dropped<T>>;
    }
    verus_exec_expr! { chunk.install_terminal(Tracked(terminal), Tracked(view)) };
    {
        proof_with! { => Tracked(dropped) }
        chunk.drop_slots();
    }
    proof_with! { |= Tracked(dropped) }
    ()
}

/// From the state a quiescent bounded queue is left in, through the quiescent slot state, the covering view and the
/// terminal packet, to the single scan: the scanned items are the tickets from the reader's ticket to the writer's end.
#[verus_verify]
#[verus_spec(
    with Ghost(slots): Ghost<Seq<PointerSlot<T>>>,
        Tracked(protocol): Tracked<<PointerSlot<T> as Sealed>::BoundedProtocol>,
        Ghost(key): Ghost<BoundedKey>, Ghost(namespace): Ghost<int>,
        Ghost(reader_id): Ghost<Loc>, Ghost(writer_id): Ghost<Loc>, Ghost(initial): Ghost<ThreadView>,
        Tracked(writer): Tracked<PhysicalWriter>, Tracked(reader): Tracked<Option<PhysicalReader>>,
        Tracked(receipt): Tracked<Option<ParkedReceipt>>, Tracked(view): Tracked<ViewSeen>,
        Tracked(offered): Tracked<&<PointerSlot<T> as Sealed>::Offered>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(chunk).terminal_empty(), old(chunk).slot_values() == slots, slots.len() <= usize::MAX,
        PointerSlot::<T>::bounded_slots_match(protocol, slots, key, namespace, reader_id, writer_id, initial),
        writer.id() == writer_id, !writer@.reserved,
        reader matches Some(r) ==> r.id() == reader_id && !r@.claimed() && !r@.parked && !r@.taken && !r@.front_parked,
        receipt matches Some(c) ==> {
            &&& reader.is_none()
            &&& c.id() == protocol.reader_parking_id()
            &&& c.mark() matches Some(m) && m.reader == reader_id && !m.progress.claimed()
                && !m.progress.taken && !m.progress.front_parked
        },
        receipt.is_none() ==> reader.is_some(),
        view@.contains(writer@.seen),
        view@.contains(match receipt {
            Some(c) => c.mark().unwrap().progress.seen,
            None => reader.unwrap()@.seen,
        }),
        PointerSlot::<T>::offered_registry(*offered) == PointerSlot::<T>::protocol_registry(protocol),
        (match receipt {
            Some(c) => c.mark().unwrap().progress.ticket,
            None => reader.unwrap()@.ticket,
        }) <= PointerSlot::<T>::offered_ticket(*offered) < writer@.end,
    ensures
        final(chunk).terminal_empty(),
        dropped@.contains_key(PointerSlot::<T>::offered_ticket(*offered)),
        dropped@[PointerSlot::<T>::offered_ticket(*offered)].value() == PointerSlot::<T>::offered_item(*offered),
        forall |t: int| #[trigger] dropped@.contains_key(t) <==> (match receipt {
            Some(c) => c.mark().unwrap().progress.ticket,
            None => reader.unwrap()@.ticket,
        }) <= t < writer@.end,
    opens_invariants any
    no_unwind
)]
fn scan_quiescent_compact<T: CompactPointer>(chunk: &mut Chunk<T, PointerSlot<T>>) {
    proof_decl! {
        compact_reader_parking::<T>(protocol);
        sealed::quiescent_inputs(writer, reader, receipt, protocol.reader_parking_id(), reader_id);
        let tracked quiescent = PointerSlot::<T>::quiesce_slots(
            protocol, slots, key, namespace, reader_id, writer_id, initial, writer, reader, receipt);
        PointerSlot::<T>::quiescent_offered_is_item(&quiescent, offered);
        PointerSlot::<T>::quiescent_covered_from_views(quiescent, view@);
        PointerSlot::<T>::quiescent_items_cover_window(quiescent);
        let tracked terminal = PointerSlot::<T>::terminal_of_quiescent(quiescent, view@);
        let tracked dropped: Map<int, Dropped<T>>;
    }
    verus_exec_expr! { chunk.install_terminal(Tracked(terminal), Tracked(view)) };
    {
        proof_with! { => Tracked(dropped) }
        chunk.drop_slots();
    }
    proof_with! { |= Tracked(dropped) }
    ()
}

/// The claimed front yields a drop receipt for the original enqueue, together with all later tickets.
#[verus_verify]
#[verus_spec(owned =>
    with Tracked(producer): Tracked<FreeRoles>, Tracked(consumer): Tracked<FreeRoles>,
        Tracked(view): Tracked<ViewSeen>, Tracked(enqueue): Tracked<CompactEnqueueEvidence<T>>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        !old(core).without_bounded_protocol(),
        old(core).compact_bounded_protocol().matches_core(old(core)),
        !producer.locked(), !consumer.locked(),
        producer.holds_writer_role(), consumer.holds_reader_role(), !consumer.reader_unparked(), consumer.reader_front_unparked(),
        producer.visible_in(view@), consumer.visible_in(view@),
        producer.writer_id() == old(core).compact_bounded_protocol().writer_id(),
        consumer.reader_id() == old(core).compact_bounded_protocol().reader_id(),
        consumer.flag() == old(core).role_fields().consumer_flag().id(),
        consumer.parking() == Some(old(core).compact_bounded_protocol().parking_identity()),
        old(core).initial_allocation_view() matches Some(initial) && view@.contains(initial),
        PointerSlot::<T>::enqueued(enqueue).registry == old(core).compact_bounded_protocol().registry_id(),
        PointerSlot::<T>::enqueued(enqueue).ticket == consumer.first(),
        consumer.first() < producer.writer_end(),
    ensures
        final(core).allocation_retired(), owned.terminal_empty(),
        dropped@.contains_key(consumer.first()),
        dropped@[consumer.first()].value() == PointerSlot::<T>::enqueued(enqueue).item,
        forall |ticket: int| #[trigger] dropped@.contains_key(ticket)
            <==> consumer.first() <= ticket < producer.writer_end(),
    opens_invariants any
    no_unwind
)]
unsafe fn the_claimed_front_is_dropped_with_the_remaining_items<T: CompactPointer>(
    core: &mut Core<T, PointerSlot<T>>,
) -> Box<Chunk<T, PointerSlot<T>>> {
    proof_decl! {
        let tracked offer = compact_offer(enqueue);
        let tracked dropped: Map<int, Dropped<T>>;
    }
    // SAFETY: The exclusive owner withdrew both free roles and retained their views.
    let mut chunk = unsafe {
        proof_with! { Tracked(producer), Tracked(consumer), Tracked(view), Tracked(Some(&offer)) }
        core.teardown_bounded()
    };
    {
        proof_with! { => Tracked(dropped) }
        chunk.drop_slots();
    }
    proof_with! { |= Tracked(dropped) }
    chunk
}

/// The final reader can still have a front parked by the unified peek.
/// All tickets from the published head through the last accepted offer
/// must reach the in-place scan, with exactly one result per ticket.
///
/// # Safety
/// Only the exclusive destructor may reclaim this allocation. It must
/// never visit the original cursor or the retired allocation again.
#[verus_verify]
#[verus_spec(owned =>
    with Tracked(writer): Tracked<PhysicalWriter>, Tracked(reader): Tracked<PhysicalReader>,
        Tracked(view): Tracked<ViewSeen>, Tracked(offer): Tracked<Option<&single_chain::Offer<S>>>
        -> dropped: Tracked<Map<int, Dropped<T>>>
    requires
        old(core).bounded_spsc_attached(),
        writer.id() == old(core).spsc_writer_id(), !writer@.reserved,
        reader.id() == old(core).spsc_reader_id(), reader@.at_published_head(), !reader@.parked,
        view@.contains(writer@.seen), view@.contains(reader@.seen),
        offer matches Some(o) ==> o.registry() == old(core).spsc_registry_id(),
    ensures
        final(core).allocation_retired(), owned.terminal_empty(),
        forall |p: int| #[trigger] dropped@.contains_key(p) <==> reader@.published <= p < writer@.end,
        offer matches Some(o) ==> {
            let p = o.record().ticket;
            &&& reader@.published <= p < writer@.end ==> dropped@[p].value() == S::item(o.record().payload)
        },
    opens_invariants any
    no_unwind
)]
unsafe fn a_parked_peek_keeps_the_ticket_in_the_bounded_scan<T, S: BoundedFinal<T>>(
    core: &mut Core<T, S>,
) -> Box<Chunk<T, S>> {
    proof_decl! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        let ghost meta = core.bounded_meta_opt().unwrap();
        let ghost slots = meta.binding.slot_values();
        let tracked mut r = reader;
        let tracked front = withdraw_front(
            &*core, &mut r, view, create_open_invariant_credit(), create_open_invariant_credit(),
        );
    }
    let protocol = core.take_bounded_protocol();
    proof_decl! {
        let tracked (state, cover) = S::finish_bounded(
            protocol.get(), slots, meta.key, meta.initial, writer, r, front, view, offer,
        );
        ThreadView::contains_trans(cover@, meta.initial, core.initial_allocation_view().unwrap());
        let tracked mut seen = cover;
        let tracked dropped;
    }
    // SAFETY: This owner holds the original bounded allocation, with
    // both roles returned and no slot word lent to a consumer.
    let mut chunk = unsafe {
        proof_with! { Ghost(meta.binding), Tracked(&mut seen) }
        core.reclaim_bounded_first()
    };
    chunk.slot_count_fits();
    verus_exec_expr! { chunk.install_terminal(Tracked(state), Tracked(cover)) };
    {
        proof_with! { => Tracked(dropped) }
        chunk.drop_slots();
    }
    proof! {
        if let Some(o) = offer {
            let p = o.record().ticket;
            if reader@.published <= p < writer@.end {
                assert(S::items(state).contains_key(p));
                assert(dropped.contains_key(p));
                assert(dropped[p].value() == S::items(state)[p]);
            }
        }
    }
    proof_with! { |= Tracked(dropped) }
    chunk
}

/// The first two offers into an idle two-place queue must both fit.
/// The unified peek parks the first lease. The later item stays in its
/// slot, even if the two values compare equal.
#[verus_verify]
#[verus_spec(opens_invariants any)]
fn bounded_cleanup_recovers_the_peek_and_the_following_offer<T, S: BoundedFinal<T>>(
    first: T,
    second: T,
) {
    proof_decl! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        assert(2 < crate::queues::queue_utils::MAX_SIZE) by (compute);
        let tracked raw_producer;
        let tracked raw_writer;
        let tracked raw_consumer;
        let tracked raw_reader;
        let tracked pending;
        let tracked start;
        let tracked prepared;
    }
    let mut core = {
        proof_with! { Ghost(true), Ghost(false), Ghost(false) =>
            (Tracked(raw_producer), Tracked(raw_writer), Tracked(raw_consumer), Tracked(raw_reader),
             Tracked(start), Tracked(pending), _)
        }
        Core::<T, S>::bounded_for_handles(2, true, true)
    };
    {
        proof_with! { Ghost(2u64), Ghost(true), Tracked(start), Tracked(&pending),
            Tracked(raw_consumer), Tracked(raw_producer) => Tracked(prepared)
        }
        core.prepare_bounded_handles();
    }
    proof_decl! {
        let tracked (ready, consumer, reader, producer, writer) = prepared;
        let tracked role = producer.tracked_unwrap();
        let tracked other = consumer.tracked_unwrap();
        let tracked mut writer_view = raw_writer.join(ready.producer_startup);
        let tracked reader_view = raw_reader.join(ready.checkout_seen);
        let tracked state = writer.tracked_unwrap().into_progress(core.role_fields().producer_flag().id(), role.stamp());
        let tracked (_, mut physical, _) = reader.tracked_unwrap().into_spsc(
            core.role_fields().consumer_flag().id(), other.stamp(),
        );
        core.without_mc_excludes_mc_enrolled(core.spsc_reader_id());
        core.reader_enrollment_unique(physical.id(), core.spsc_reader_id());
        ThreadView::contains_trans(writer_view@, raw_writer@, role.required_view());
        assert(state.writer()@.floor.position == 0 && state.writer()@.end == 0);
        let tracked w1;
        let tracked w2;
        let tracked p1;
        let tracked sent;
        let tracked next;
        let tracked reject1;
        let tracked reject2;
    }
    // SAFETY: The constructor returned its exclusive writer and producer role.
    let _one = unsafe {
        proof_with! { Tracked(state), Tracked(role), Tracked(&mut writer_view) =>
            (Tracked(w1), Tracked(p1), Tracked(sent), Tracked(reject1))
        }
        core.sp_offer(first)
    };
    proof_decl! {
        let ghost after_first = writer_view@;
        if _one.is_err() {
            assert(reject1.is_some());
            assert(reject1.unwrap().observed.1.position + 4 == 0);
            assert(false);
        }
        assert(_one.is_ok());
    }
    // SAFETY: The first call returned the same producer role and its new writer.
    let _two = unsafe {
        proof_with! { Tracked(w1), Tracked(p1), Tracked(&mut writer_view) =>
            (Tracked(w2), _, Tracked(next), Tracked(reject2))
        }
        core.sp_offer(second)
    };
    proof_decl! {
        if _two.is_err() {
            assert(reject2.is_some());
            assert(reject2.unwrap().observed.1.position + 4 == 2);
            assert(false);
        }
        assert(_two.is_ok());
        let tracked receipt = sent.tracked_unwrap();
        let tracked last = next.tracked_unwrap();
        assert(receipt.record().ticket == 0 && last.record().ticket == 1);
        let tracked mut view = writer_view.join(reader_view);
        let ghost start = view@;
        ThreadView::contains_trans(start, reader_view@, physical@.seen);
        ThreadView::contains_trans(writer_view@, after_first, receipt.record().message.message);
        ThreadView::contains_trans(start, writer_view@, receipt.record().message.message);
        core.expose_consumer_mode();
        let tracked (cursor, _) = core.unpark_spsc_consumer(
            &mut physical, None, view, create_open_invariant_credit(), create_open_invariant_credit(),
            create_open_invariant_credit(), create_open_invariant_credit(),
        );
        let tracked mut active = RawUnifiedActiveFront { spsc: Some(cursor), mp: None, bmp_held: None };
        let tracked mut reading = Some(physical);
        let tracked claimed;
        let tracked empty;
    }
    // SAFETY: Only this consumer has the reader and its current cursor.
    let _peek = unsafe {
        proof_with! { Tracked(&mut active), Tracked(&mut reading), Tracked(&mut view) =>
            (Tracked(claimed), Tracked(empty))
        }
        core.sc_peek()
    };
    proof! {
        if _peek.is_none() {
            let tracked miss = empty.tracked_unwrap();
            miss.excludes_published(&receipt);
            ThreadView::contains_trans(miss.observed_from(), start, receipt.record().message.message);
            assert(false);
        }
        claimed.tracked_unwrap().agrees_with(&receipt);
        assert(*_peek.unwrap() == first);
    }
    proof_decl! {
        let tracked mut r = reading.tracked_unwrap();
        let tracked front = active.spsc.tracked_unwrap();
        let ghost before_park = view@;
        core.park_spsc_consumer(
            front, &mut r, &mut view, create_open_invariant_credit(),
            create_open_invariant_credit(), create_open_invariant_credit(),
        );
        assert(r@.front_parked && r@.published == 0);
        ThreadView::contains_trans(start, writer_view@, w2.required_view());
        ThreadView::contains_trans(before_park, start, w2.required_view());
        ThreadView::contains_trans(view@, before_park, w2.required_view());
        let ghost base = w2.writer()@.seen.join(w2.startup());
        if w2.cursor_park().is_some() {
            ThreadView::contains_trans(w2.required_view(), base, w2.writer()@.seen);
        }
        ThreadView::contains_trans(view@, w2.required_view(), w2.writer()@.seen);
        let tracked (w, _) = w2.into_parts();
        let ghost meta = core.bounded_meta_opt().unwrap();
        let ghost slots = meta.binding.slot_values();
        let tracked front = withdraw_front(
            &core, &mut r, view, create_open_invariant_credit(), create_open_invariant_credit(),
        );
        let tracked e = front.tracked_borrow();
        S::spsc_parked_front_facts(slots, core.spsc_registry_id(), r@.claim.unwrap(), view@, *e);
        e.claim.agrees_with(&receipt);
    }
    let protocol = core.take_bounded_protocol();
    proof! {
        let tracked (state, cover) = S::finish_bounded(
            protocol.get(), slots, meta.key, meta.initial, w, r, front, view, Some(&last),
        );
        assert(S::suffix(slots, state, 0, cover@));
        assert(S::items(state).contains_key(0) && S::items(state)[0] == first);
        assert(S::items(state).contains_key(1) && S::items(state)[1] == second);
        assert(!S::items(state).contains_key(2));
    }
}

/// Closing the role flags returns this queue's writer and reader. A
/// separate compact parking receipt rules out a second parked lease.
#[verus_verify]
#[verus_spec(
    with Tracked(view): Tracked<ViewSeen>
    requires
        old(core).bounded_spsc_attached(), old(core).reader_enrolled(old(core).spsc_reader_id()),
        old(core).role_fields().producer_flag().ready(),
        old(core).role_fields().consumer_flag().ready(),
    opens_invariants any
)]
fn the_free_bounded_roles_cover_the_unread_interval<T, S: BoundedFinal<T>>(core: &mut Core<T, S>) {
    let (producer, consumer) = core.take_single_roles();
    proof_decl! {
        let ghost meta = core.bounded_meta_opt().unwrap();
        let ghost slots = meta.binding.slot_values();
        let tracked p = producer.get();
        let tracked c = consumer.get();
        let tracked returned = if !p.locked() && !c.locked() && p.visible_in(view@) && c.visible_in(view@) {
            let tracked w = p.into_writer(view);
            let tracked (mut r, receipt) = c.into_reader_and_receipt(view);
            core.authenticate_spsc_reader(&r, create_open_invariant_credit());
            if receipt.is_some() {
                assert(!r@.front_parked);
                assert(r@.claimed() && r@.ticket == c.first() + 1);
                None
            } else {
                let tracked front = withdraw_front(
                    &*core, &mut r, view, create_open_invariant_credit(), create_open_invariant_credit(),
                );
                assert(front.is_some() == !c.reader_front_unparked());
                Some((w, r, front))
            }
        } else {
            None
        };
    }
    let protocol = core.take_bounded_protocol();
    proof! {
        if !p.locked() && !c.locked() && p.visible_in(view@) && c.visible_in(view@) && c.reader_unparked() {
            let tracked (w, r, front) = returned.tracked_unwrap();
            let tracked (state, cover) = S::finish_bounded(
                protocol.get(), slots, meta.key, meta.initial, w, r, front, view, None,
            );
            assert(S::suffix(slots, state, 0, cover@));
            assert(forall |t: int| #[trigger] S::items(state).contains_key(t)
                <==> c.first() <= t < p.writer_end());
            if !c.reader_front_unparked() {
                assert(S::items(state).contains_key(c.first()));
            }
        }
    }
}
