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
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::consumer_claim::teardown::FreeRoles;
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
use crate::queues::verus::bounded_physical::{PhysicalInterval, PhysicalParts, PhysicalReader};
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::bounded_spsc::Window;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::InvariantPredicate;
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
