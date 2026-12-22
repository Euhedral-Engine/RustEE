// verus: proven
//! Live producer progress and the consumer's affine handback.

use super::{
    PhysicalInterval, PhysicalInvariant, PhysicalKey, PhysicalParts, PhysicalReader, pack_physical,
    physical_parts_valid,
};
use crate::queues::sp_access::verus::{HeadFloor, ProducerTickets};
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::thread_view::{Objective, ThreadView};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub(in crate::queues) ghost struct WriterProgress {
    pub tickets: ProducerTickets,
    pub end: int,
    pub reserved: bool,
    pub seen: ThreadView,
    pub floor: HeadFloor,
    pub pending_refresh: Option<HeadFloor>,
}

pub(in crate::queues) type PhysicalWriter = GhostVar<WriterProgress>;

pub(in crate::queues) type LiveParts<R, E, V> = (
    PhysicalParts<R, E, V>, (GhostVarAuth<WriterProgress>, Option<PhysicalReader>),
);

pub(in crate::queues) struct LiveInterval;

pub(in crate::queues) open spec fn writer_matches<R>(window: Window<R>, capacity: usize, writer: WriterProgress) -> bool {
    &&& writer.tickets == window.tickets
    &&& writer.end == window.end()
    &&& writer.reserved == window.reservation().is_some()
    &&& window.tickets.visible(writer.seen)
    &&& covers_head_message(window.head, writer.floor)
    &&& writer.seen.contains(writer.floor.seen)
    &&& window.tickets.positions().epoch == writer.floor.position + 2 * capacity
    &&& writer.pending_refresh matches Some(floor) ==> {
        &&& !writer.reserved && writer.end == window.tail_ticket()
        &&& window.tickets.positions().epoch == window.tickets.positions().tail
        &&& writer.floor.position < floor.position <= window.tickets.positions().tail
        &&& covers_head_message(window.head, floor)
    }
}

/// The reader retains the exact advertised head and the view of its last publication.
pub(in crate::queues) open spec fn reader_matches_head<R>(
    window: Window<R>, reader: super::ReaderProgress,
) -> bool {
    &&& reader.published == window.head_ticket()
    &&& sees_latest(window.head.word(), reader.seen, window.head.tip())
}

impl<R: Objective, E: Objective, V> InvariantPredicate<PhysicalKey<R, E, V>, LiveParts<R, E, V>> for LiveInterval {
    closed spec fn inv(key: PhysicalKey<R, E, V>, live: LiveParts<R, E, V>) -> bool {
        let (parts, (writer, parked)) = live;
        &&& PhysicalInterval::inv(key, parts)
        &&& reader_matches_head(Window::from_parts(parts.0), parts.1.1.1.0@)
        &&& writer.id() == key.writer
        &&& writer_matches(Window::from_parts(parts.0), key.window.capacity, writer@)
        &&& writer@.reserved ==> !parts.1.1.1.1.contains_key(key.index(writer@.end))
        &&& parked.is_some() == parts.1.1.1.0@.parked
        &&& parked matches Some(reader) ==> {
            &&& reader.id() == key.reader
            &&& reader@ == parts.1.1.1.0@
            &&& !reader@.claimed
        }
    }
}

pub(in crate::queues) proof fn live_parts_valid<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, live: LiveParts<R, E, V>,
)
    requires LiveInterval::inv(key, live),
    ensures
        PhysicalInterval::inv(key, live.0),
        reader_matches_head(Window::from_parts(live.0.0), live.0.1.1.1.0@),
        live.1.0.id() == key.writer,
        writer_matches(Window::from_parts(live.0.0), key.window.capacity, live.1.0@),
        live.1.0@.reserved ==> !live.0.1.1.1.1.contains_key(key.index(live.1.0@.end)),
        live.1.1.is_some() == live.0.1.1.1.0@.parked,
        live.1.1 matches Some(reader) ==> {
            &&& reader.id() == key.reader
            &&& reader@ == live.0.1.1.1.0@
            &&& !reader@.claimed
        },
{}

pub(in crate::queues) proof fn assemble<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked writer: GhostVarAuth<WriterProgress>, tracked parked: Option<PhysicalReader>,
) -> (tracked live: LiveParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts), writer.id() == key.writer,
        reader_matches_head(Window::from_parts(parts.0), parts.1.1.1.0@),
        writer_matches(Window::from_parts(parts.0), key.window.capacity, writer@),
        writer@.reserved ==> !parts.1.1.1.1.contains_key(key.index(writer@.end)),
        parked.is_some() == parts.1.1.1.0@.parked,
        parked matches Some(reader) ==> reader.id() == key.reader
            && reader@ == parts.1.1.1.0@ && !reader@.claimed,
    ensures LiveInterval::inv(key, live), live == (parts, (writer, parked)),
{
    (parts, (writer, parked))
}

/// Parks the original unclaimed consumer fragment in an opened protocol.
pub(in crate::queues) proof fn park_reader<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>, tracked mut reader: PhysicalReader,
) -> (tracked next: LiveParts<R, E, V>)
    requires LiveInterval::inv(key, live), reader.id() == key.reader, !reader@.claimed, !reader@.parked,
    ensures
        LiveInterval::inv(key, next),
        next.1.1 matches Some(parked) && parked.id() == reader.id()
            && parked@ == (super::ReaderProgress { parked: true, ..reader@ }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, _)) = live;
    let tracked (words, (cells, (Ghost(publication), (mut authority, vacant)))) = parts;
    authority.agree(&reader);
    let ghost prior = reader@;
    authority.update(&mut reader, super::ReaderProgress { parked: true, ..prior });
    let tracked window = Window::unpack(words, key.window);
    assert(super::physical_valid(key, window, cells, publication, authority@, vacant));
    let tracked parts = pack_physical(key, window, cells, publication, authority, vacant);
    assemble(key, parts, writer, Some(reader))
}

} // verus!
