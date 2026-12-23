// verus: proven
//! Checks installation and single-pass cleanup of both physical terminal packets.

#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::compact_payload::physical::packed_item;
use crate::queues::chunk::retirement::packet::{
    CompactKey, TaggedKey, compact_key, prepare_complete, tagged_key,
};
use crate::queues::chunk::retirement::slots::{pack_compact, pack_tagged};
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::verus::bounded_physical::{PhysicalInterval, PhysicalParts, PhysicalReader};
use crate::queues::verus::bounded_spsc::Window;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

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
        let tracked terminal = pack_compact(chunk.slot_values(), key, state, view@);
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
