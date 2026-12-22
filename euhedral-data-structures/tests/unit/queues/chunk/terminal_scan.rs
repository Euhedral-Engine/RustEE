// verus: proven
//! Verifies the shared split traversal from the original Chunk and terminal packet.

mod packet;
mod slots;

use self::packet::{
    CompactKey, CompactParts, TaggedKey, TaggedParts, compact_key, prepare_complete,
    remaining_from, tagged_key,
};
use self::slots::{drop_compact_slot, drop_tagged_slot};
use crate::queues::chunk::compact_payload::physical as compact;
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot, TaggedSlot};
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::verus::bounded_physical::terminal::terminal_valid;
use crate::queues::verus::bounded_physical::{PhysicalInterval, PhysicalParts, PhysicalReader};
use crate::queues::verus::bounded_spsc::Window;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

fn split_scan_tagged<T>(
    slots: &mut [TaggedSlot<T>], Ghost(key): Ghost<TaggedKey<T>>,
    Tracked(state): Tracked<TaggedParts<T>>, Tracked(view): Tracked<ViewSeen>,
)
    requires
        tagged_key(old(slots)@, key),
        terminal_valid(key, state, view@), remaining_from(key, state, 0),
    opens_invariants any
    no_unwind
{
    let ghost original = slots@;
    let ghost mut index = 0int;
    let tracked mut pending = state;
    let mut remaining = slots;
    loop
        invariant
            tagged_key(original, key),
            remaining@ == original.subrange(index, original.len() as int),
            0 <= index <= original.len(),
            remaining@.len() + index == original.len(),
            terminal_valid(key, pending, view@),
            remaining_from(key, pending, index),
        ensures remaining_from(key, pending, original.len() as int),
        decreases remaining@.len(),
    {
        if remaining.is_empty() {
            break;
        }
        let split = remaining.split_at_mut(1);
        let slot = &mut split.0[0];
        let tail = split.1;
        proof {
            assert(0 <= index < original.len() <= usize::MAX);
            assert((index as usize) as int == index);
            assert(*slot == original[(index as usize) as int]);
            assert(tail@ =~= original.subrange(index + 1, original.len() as int));
        }
        let rest = drop_tagged_slot(slot, Ghost(original), Ghost(key), Ghost(index as usize),
            Tracked(pending), Tracked(view));
        remaining = tail;
        proof {
            pending = rest.get();
            index = index + 1;
        }
    }
    proof {
        assert(pending.0.dom().is_empty());
        assert(pending.1.dom().is_empty());
        assert(pending.2.dom().is_empty());
    }
}

fn split_scan_compact<T: CompactPointer>(
    slots: &mut [PointerSlot<T>], Ghost(key): Ghost<CompactKey<T>>,
    Tracked(state): Tracked<CompactParts<T>>, Tracked(view): Tracked<ViewSeen>,
)
    requires
        compact_key(old(slots)@, key),
        terminal_valid(key, state, view@), remaining_from(key, state, 0),
    opens_invariants any
    no_unwind
{
    let ghost original = slots@;
    let ghost mut index = 0int;
    let tracked mut pending = state;
    let mut remaining = slots;
    loop
        invariant
            compact_key(original, key),
            remaining@ == original.subrange(index, original.len() as int),
            0 <= index <= original.len(),
            remaining@.len() + index == original.len(),
            terminal_valid(key, pending, view@),
            remaining_from(key, pending, index),
        ensures remaining_from(key, pending, original.len() as int),
        decreases remaining@.len(),
    {
        if remaining.is_empty() {
            break;
        }
        let split = remaining.split_at_mut(1);
        let slot = &mut split.0[0];
        let tail = split.1;
        proof {
            assert(0 <= index < original.len() <= usize::MAX);
            assert((index as usize) as int == index);
            assert(*slot == original[(index as usize) as int]);
            assert(tail@ =~= original.subrange(index + 1, original.len() as int));
        }
        let rest = drop_compact_slot(slot, Ghost(original), Ghost(key), Ghost(index as usize),
            Tracked(pending), Tracked(view));
        remaining = tail;
        proof {
            pending = rest.get();
            index = index + 1;
        }
    }
    proof {
        assert(pending.0.dom().is_empty());
        assert(pending.1.dom().is_empty());
        assert(pending.2.dom().is_empty());
    }
}

fn cleanup_tagged_chunk<T>(
    chunk: &mut Chunk<T, TaggedSlot<T>>, Ghost(binding): Ghost<FirstChunkBinding<T, TaggedSlot<T>>>,
    Ghost(key): Ghost<TaggedKey<T>>,
    Tracked(parts): Tracked<PhysicalParts<tagged::PublicationParts<T>, tagged::Vacancy<T>, u8>>,
    Tracked(reader): Tracked<PhysicalReader>, Tracked(view): Tracked<ViewSeen>,
)
    requires
        old(chunk).slot_values() == binding.slot_values(), tagged_key(binding.slot_values(), key),
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, !reader@.claimed,
        Window::from_parts(parts.0).reservation().is_none(),
        view@.contains(key.initial), view@.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> view@.contains(parts.1.1.0@[i].1.message),
    opens_invariants any
    no_unwind
{
    let tracked state = prepare_complete(key, parts, reader, view@);
    split_scan_tagged(chunk.terminal_slots(), Ghost(key), Tracked(state), Tracked(view));
}

fn cleanup_compact_chunk<T: CompactPointer>(
    chunk: &mut Chunk<T, PointerSlot<T>>, Ghost(binding): Ghost<FirstChunkBinding<T, PointerSlot<T>>>,
    Ghost(key): Ghost<CompactKey<T>>,
    Tracked(parts): Tracked<PhysicalParts<compact::PublicationParts<T>, (), *mut u8>>,
    Tracked(reader): Tracked<PhysicalReader>, Tracked(view): Tracked<ViewSeen>,
)
    requires
        old(chunk).slot_values() == binding.slot_values(), compact_key(binding.slot_values(), key),
        PhysicalInterval::inv(key, parts), reader.id() == key.reader, !reader@.claimed,
        Window::from_parts(parts.0).reservation().is_none(),
        view@.contains(key.initial), view@.contains(reader@.seen),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> view@.contains(parts.1.1.0@[i].1.message),
    opens_invariants any
    no_unwind
{
    let tracked state = prepare_complete(key, parts, reader, view@);
    split_scan_compact(chunk.terminal_slots(), Ghost(key), Tracked(state), Tracked(view));
}
} // verus!
