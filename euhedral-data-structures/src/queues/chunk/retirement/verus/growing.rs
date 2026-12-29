// verus: proven
//! Transfer a growing chunk's remaining ownership to the in-place scanner.

use super::super::packet::{compact_key, remaining_from, tagged_key};
use super::super::sealed::SlotRetirement;
use super::super::slots::{pack_compact_scan, pack_tagged_scan};
use super::tagged_key as tagged_life_key;
use crate::queues::chunk::boxed_storage::{CompactTerminal, TaggedTerminal};
use crate::queues::chunk::compact_payload::physical::{self as compact, packed_item};
use crate::queues::chunk::slot_link::returned::{Payload, expose_compact_accepts};
use crate::queues::chunk::tagged_payload::physical as tagged;
use crate::queues::chunk::{CompactPointer, LINK, LINK_ADDRESS, PointerSlot, TaggedSlot};
use crate::queues::core::assembly::activation::physical::physical_cells;
use crate::queues::verus::bounded_physical::PhysicalKey;
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::growing_physical::cleanup::{
    FinalLink, GuardedLife, quiescent, same_layout, withdraw,
};
use crate::queues::verus::growing_physical::life::LifeKey;
use crate::queues::verus::growing_physical::shares::{guarded_key, remaining};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;

verus! {

/// The scanner consults only the cell sequence and the slot predicates.
/// It has no use for the producer's counter or parking identities.
pub(super) open spec fn layout<R, E, V>(key: LifeKey<R, E, V>) -> PhysicalKey<R, E, V> {
    PhysicalKey {
        window: BoundedKey { cells: key.cells, ..arbitrary::<BoundedKey>() },
        vacancy: key.empty, payload: key.full, records: key.records, vacant: key.vacant,
        initial: key.initial, reader: key.reader, registry: Some(key.registry),
        ..arbitrary::<PhysicalKey<R, E, V>>()
    }
}

pub(in crate::queues::chunk) proof fn tagged_packet<T, A>(
    slots: Seq<TaggedSlot<T>>,
    tracked life: GuardedLife<tagged::PublicationParts<T>, tagged::Vacancy<T>, u8, A>,
    tracked link: Option<FinalLink<tagged::Vacancy<T>, u8, A>>,
    tracked reader: Frac<A>, tracked seen: ViewSeen,
) -> (tracked out: (A, TaggedTerminal<T>))
    requires
        quiescent(|word: u8| word == LINK, life, link, seen@),
        life.key == guarded_key(
            tagged_life_key(slots, life.key.first, life.key.initial, life.key.registry, life.key.reader),
            reader.resource(), reader.id(),
        ),
        reader.frac() == remaining(slots.len()),
    ensures
        out.0 == reader.resource(),
        TaggedSlot::<T>::suffix(slots, out.1, 0, seen@),
        TaggedSlot::<T>::items(out.1).dom() == life.records.dom(),
        forall |p: int| #[trigger] life.records.contains_key(p) ==>
            TaggedSlot::<T>::items(out.1)[p] == life.records[p].0.0.value().value(),
{
    let ghost key = tagged_life_key(slots, life.key.first, life.key.initial, life.key.registry, life.key.reader);
    let ghost scan = layout(key);
    let ghost marker = |word: u8| word == LINK;
    let ghost original = life;
    let ghost view = seen@;
    let cells = physical_cells(slots, |s: TaggedSlot<T>| s.bounded_word());
    assert(cells =~= key.cells) by {
        assert forall |i: int| 0 <= i < slots.len() implies #[trigger] cells[i] == key.cells[i] by {
            slots[i].bounded_word_is_tag();
        };
    };
    assert(tagged_key(slots, scan));
    assert(same_layout(key, scan, marker));
    let tracked (allocation, parts) = withdraw(key, scan, marker, life, link, reader, seen);
    assert(remaining_from(scan, parts, 0, None));
    let tracked terminal = pack_tagged_scan(slots, scan, parts, view, None);
    assert(TaggedSlot::<T>::items(terminal).dom() =~= original.records.dom());
    (allocation, terminal)
}

pub(in crate::queues::chunk) proof fn compact_packet<T: CompactPointer, A>(
    slots: Seq<PointerSlot<T>>, key: LifeKey<compact::PublicationParts<T>, (), *mut u8>,
    tracked life: GuardedLife<compact::PublicationParts<T>, (), *mut u8, A>,
    tracked link: Option<FinalLink<(), *mut u8, A>>,
    tracked reader: Frac<A>, tracked seen: ViewSeen,
) -> (tracked out: (A, CompactTerminal<T>))
    requires
        quiescent(|word: *mut u8| word.addr() == LINK_ADDRESS, life, link, seen@),
        PointerSlot::<T>::accepts(key, slots),
        life.key == guarded_key(key, reader.resource(), reader.id()),
        reader.frac() == remaining(slots.len()),
    ensures
        out.0 == reader.resource(),
        PointerSlot::<T>::suffix(slots, out.1, 0, seen@),
        PointerSlot::<T>::items(out.1).dom() == life.records.dom(),
        forall |p: int| #[trigger] life.records.contains_key(p) ==>
            PointerSlot::<T>::items(out.1)[p] == packed_item(life.records[p].0),
{
    expose_compact_accepts(key, slots);
    let ghost scan = layout(key);
    let ghost marker = |word: *mut u8| word.addr() == LINK_ADDRESS;
    let ghost original = life;
    let ghost view = seen@;
    let cells = physical_cells(slots, |s: PointerSlot<T>| s.bounded_word());
    assert(cells =~= key.cells) by {
        assert forall |i: int| 0 <= i < slots.len() implies #[trigger] cells[i] == key.cells[i] by {
            slots[i].bounded_word_is_tag();
        };
    };
    assert(compact_key(slots, scan));
    assert(same_layout(key, scan, marker));
    let tracked (allocation, parts) = withdraw(key, scan, marker, life, link, reader, seen);
    assert(remaining_from(scan, parts, 0, None));
    let tracked terminal = pack_compact_scan(slots, scan, parts, view, None);
    assert(PointerSlot::<T>::items(terminal).dom() =~= original.records.dom());
    (allocation, terminal)
}

} // verus!
