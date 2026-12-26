// verus: proven
//! Live producer progress and the consumer's affine handback.

use super::parked::{
    ParkedReceipt, ParkedSlot, parked_mark_id, parked_park, parked_reader, parked_unpark,
    parked_well_formed,
};
use super::publications::{ActivePublications, active_matches, record_claimed, snapshot};
use super::{
    PhysicalInterval, PhysicalInvariant, PhysicalKey, PhysicalParts, PhysicalReader,
    advance_claim_view, all_cells, cell_valid, current, distinct_slots, finish_clear,
    pack_physical, physical_parts_valid, receive,
};
use crate::queues::sp_access::verus::{HeadFloor, ProducerTickets};
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::front_history::{FrontRead, classify_acquire};
use crate::queues::verus::publication_registry::ClaimedPublication;
use crate::queues::verus::sp_credit::sees_latest;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
};
use euhedral_weak_memory::thread_view::{
    Objective, ThreadView, ViewSeen, group_thread_view_axioms,
};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) ghost struct WriterProgress {
    pub tickets: ProducerTickets,
    pub end: int,
    pub reserved: bool,
    pub seen: ThreadView,
    pub floor: HeadFloor,
    pub pending_refresh: Option<HeadFloor>,
    pub initial: ThreadView,
    pub park_token: Option<Loc>,
}

pub(in crate::queues) type PhysicalWriter = GhostVar<WriterProgress>;

pub(in crate::queues) type LiveParts<R, E, V> = (
    PhysicalParts<R, E, V>, (GhostVarAuth<WriterProgress>, (ParkedSlot, ActivePublications<R, V>)),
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

pub(in crate::queues) open spec fn writer_matches_key(writer: WriterProgress, key: BoundedKey) -> bool {
    &&& writer.tickets.positions().head == key.head
    &&& writer.tickets.tail_word().loc() == key.tail
    &&& writer.tickets.epoch_word().loc() == key.epoch
    &&& writer.tickets.positions().window == 2 * key.capacity
    &&& writer.tickets.positions().epoch == writer.floor.position + writer.tickets.positions().window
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
        let (parts, (writer, (parked, journal))) = live;
        &&& PhysicalInterval::inv(key, parts)
        &&& key.registry matches Some(registry)
            && active_matches(key, Window::from_parts(parts.0), parts.1.1.0@, journal, registry)
        &&& reader_matches_head(Window::from_parts(parts.0), parts.1.1.1.0.0@)
        &&& writer.id() == key.writer
        &&& writer@.initial == key.initial
        &&& writer@.park_token.is_none()
        &&& writer_matches(Window::from_parts(parts.0), key.window.capacity, writer@)
        &&& writer@.reserved ==> !parts.1.1.1.1.contains_key(key.index(writer@.end))
        &&& forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> writer@.seen.contains(parts.1.1.0@[i].1.message)
        &&& parked_well_formed(parked) && parked_mark_id(parked) == key.parking
        &&& parked_reader(parked).is_some() == parts.1.1.1.0.0@.parked
        &&& parked_reader(parked) matches Some(reader) ==> {
            &&& reader.id() == key.reader
            &&& reader@ == parts.1.1.1.0.0@
            &&& !reader@.claimed()
        }
    }
}

pub(in crate::queues) proof fn live_parts_valid<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, live: LiveParts<R, E, V>,
)
    requires LiveInterval::inv(key, live),
    ensures
        PhysicalInterval::inv(key, live.0),
        key.registry matches Some(registry)
            && active_matches(key, Window::from_parts(live.0.0), live.0.1.1.0@, live.1.1.1, registry),
        reader_matches_head(Window::from_parts(live.0.0), live.0.1.1.1.0.0@),
        live.1.0.id() == key.writer,
        live.1.0@.initial == key.initial,
        live.1.0@.park_token.is_none(),
        writer_matches(Window::from_parts(live.0.0), key.window.capacity, live.1.0@),
        live.1.0@.reserved ==> !live.0.1.1.1.1.contains_key(key.index(live.1.0@.end)),
        forall |i: usize| #[trigger] live.0.1.1.0@.contains_key(i)
            ==> live.1.0@.seen.contains(live.0.1.1.0@[i].1.message),
        parked_well_formed(live.1.1.0) && parked_mark_id(live.1.1.0) == key.parking,
        parked_reader(live.1.1.0).is_some() == live.0.1.1.1.0.0@.parked,
        parked_reader(live.1.1.0) matches Some(reader) ==> {
            &&& reader.id() == key.reader
            &&& reader@ == live.0.1.1.1.0.0@
            &&& !reader@.claimed()
        },
{}

pub(in crate::queues) proof fn assemble<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked writer: GhostVarAuth<WriterProgress>, tracked parked: ParkedSlot,
    tracked journal: ActivePublications<R, V>,
) -> (tracked live: LiveParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts), writer.id() == key.writer,
        writer@.initial == key.initial, writer@.park_token.is_none(),
        key.registry matches Some(registry)
            && active_matches(key, Window::from_parts(parts.0), parts.1.1.0@, journal, registry),
        reader_matches_head(Window::from_parts(parts.0), parts.1.1.1.0.0@),
        writer_matches(Window::from_parts(parts.0), key.window.capacity, writer@),
        writer@.reserved ==> !parts.1.1.1.1.contains_key(key.index(writer@.end)),
        forall |i: usize| #[trigger] parts.1.1.0@.contains_key(i)
            ==> writer@.seen.contains(parts.1.1.0@[i].1.message),
        parked_well_formed(parked) && parked_mark_id(parked) == key.parking,
        parked_reader(parked).is_some() == parts.1.1.1.0.0@.parked,
        parked_reader(parked) matches Some(reader) ==> reader.id() == key.reader
            && reader@ == parts.1.1.1.0.0@ && !reader@.claimed(),
    ensures LiveInterval::inv(key, live), live == (parts, (writer, (parked, journal))),
{
    (parts, (writer, (parked, journal)))
}

/// Transfers the observed front only when this Acquire selected its publication.
pub(in crate::queues) proof fn receive_live<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, before: ThreadView, after: ThreadView,
    observed: V, read: LoadData,
) -> (tracked out: (LiveParts<R, E, V>, Option<R>, Ghost<FrontRead<V>>, Option<ClaimedPublication<R, V>>))
    requires
        LiveInterval::inv(key, live),
        old(reader).id() == key.reader, old(reader)@.at_published_head(), !old(reader)@.parked,
        before.contains(old(reader)@.seen), read.order == Ordering::Acquire,
        load_acquire(live.0.1.0[key.index(old(reader)@.ticket)].0,
            before, after, observed, read.timestamp, read.message_view),
    ensures
        LiveInterval::inv(key, out.0), out.0.1.0 == live.1.0,
        out.0.0.1.0 == live.0.1.0,
        final(reader).id() == old(reader).id(), !final(reader)@.parked,
        final(reader)@.published == old(reader)@.published,
        final(reader)@.seen == old(reader)@.seen, !final(reader)@.loaned(),
        out.2@.at(key.window.cells[key.index(old(reader)@.ticket) as int],
            old(reader)@.ticket, key.index(old(reader)@.ticket), key.vacancy, before, after),
        out.2@.follows_vacancy_floor(old(reader)@.seen),
        out.2@.point == live.0.1.0[key.index(old(reader)@.ticket)].0,
        out.2@.word == observed, out.2@.read == read,
        observed == key.vacancy || (key.payload)(observed),
        out.1.is_none() == out.2@.publication.is_none(),
        out.1.is_none() == out.3.is_none(),
        out.3 matches Some(claim) ==> {
            &&& Some(claim.registry()) == key.registry
            &&& claim.record().ticket == out.2@.ticket
            &&& claim.record().message == out.2@.publication.unwrap()
            &&& claim.record().cell == out.2@.point.loc()
            &&& claim.record().payload == out.1.unwrap()
        },
        out.1.is_none() ==> final(reader)@ == old(reader)@ && out.0 == live,
        out.1.is_some() ==> {
            &&& final(reader)@.ticket == old(reader)@.ticket + 1
            &&& final(reader)@.claim == Some(super::FrontClaim {
                slot: out.2@.point.loc(), stamp: read.timestamp, history: (key.claim_history)(out.2@.point),
            })
            &&& (key.records)(out.2@.index, out.1.unwrap(), out.2@.point, out.2@.publication.unwrap())
        },
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (parked, journal))) = live;
    parts.1.1.1.0.0.agree(reader);
    let index = key.index(reader@.ticket);
    let cell = parts.1.0[index];
    let full = current(parts.1.1.0@, index);
    assert(cell_valid(key, index, cell, full, reader@.seen));
    cell.0.get_timestamp_monotonic(reader@.seen, cell.1@.1);
    cell.0.get_timestamp_monotonic(before, cell.1@.1);
    classify_acquire(cell.0, before, after, cell.1@.0, key.vacancy, full, observed, read);
    let receipt = FrontRead {
        point: cell.0, ticket: reader@.ticket, index, word: observed,
        before, after, read, empty: cell.1@.0, current: full,
        publication: if read.timestamp == cell.1@.0 { None } else { full },
    };
    let ghost prior = parts;
    let tracked (next, right) = receive(key, parts, reader, before, after, observed, read);
    physical_parts_valid(key, next);
    next.1.1.1.0.0.agree(reader);
    let tracked (journal, claim) = if right.is_some() {
        let ghost claimed = snapshot(key, Window::from_parts(prior.0), prior.1.1.0@, receipt.ticket);
        assert(claimed.payload == right.unwrap());
        assert(claimed.message == receipt.publication.unwrap());
        let tracked (journal, claim) = record_claimed(key, prior, next, journal, key.registry.unwrap(), claimed);
        (journal, Some(claim))
    } else {
        (journal, None)
    };
    let tracked live = assemble(key, next, writer, parked, journal);
    (live, right, Ghost(receipt), claim)
}

/// Returns the exact active claim from the same reader and its current physical cell.
pub(in crate::queues) proof fn claimed_front<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: &LiveParts<R, E, V>, tracked reader: &PhysicalReader,
) -> (full: super::FrontMessage<V>)
    requires
        LiveInterval::inv(key, *live), reader.id() == key.reader, reader@.claimed(), !reader@.loaned(),
    ensures live.0.1.1.1.0.0@ == reader@, live.0.1.1.1.0.1@.is_none(), ({
        let index = key.index(reader@.ticket - 1);
        let point = live.0.1.0[index].0;
        &&& index < key.window.cells.len()
        &&& live.0.1.0.contains_key(index)
        &&& point.loc() == key.window.cells[index as int]
        &&& reader@.claim.unwrap().slot == point.loc()
        &&& reader@.claim.unwrap().stamp == full.stamp
        &&& reader@.claim.unwrap().history == (key.claim_history)(point)
        &&& point.hist().is_max_timestamp(full.stamp)
        &&& point.hist().get(full.stamp) == Some((full.word, full.message))
    }),
{
    live_parts_valid(key, *live);
    physical_parts_valid(key, live.0);
    live.0.1.1.1.0.0.agree(reader);
    let index = key.index(reader@.ticket - 1);
    assert(live.0.1.1.0@.contains_key(index));
    assert(cell_valid(key, index, live.0.1.0[index], current(live.0.1.1.0@, index), reader@.seen));
    live.0.1.1.0@[index].1
}

/// Installs the store while retaining the producer's exact reservation and authority.
pub(in crate::queues) proof fn finish_clear_live<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, prior: LiveParts<R, E, V>, tracked changed: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, clear: StoreData, start: ThreadView, after: ThreadView,
    tracked emptied: E,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, prior), old(reader).id() == key.reader,
        old(reader)@.claimed(), !old(reader)@.parked, !old(reader)@.loaned(),
        prior.0.1.1.1.0.0@ == old(reader)@,
        changed.1 == prior.1, changed.0.1.1.1.0.1 == prior.0.1.1.1.0.1, changed.0.0 == prior.0.0, changed.0.1.1 == prior.0.1.1,
        ({
            let i = key.index(old(reader)@.ticket - 1);
            let before = prior.0.1.0[i].0;
            let next = changed.0.1.0[i].0;
            &&& changed.0.1.0 == prior.0.1.0.insert(i, (next, prior.0.1.0[i].1))
            &&& (key.vacant)(i, emptied, after)
            &&& store_relaxed(before, next, start, after, key.vacancy, clear.timestamp, clear.message_view)
            &&& sees_latest(next, after, clear.timestamp)
        }),
        start.contains(old(reader)@.seen), after.contains(start), clear.order == Ordering::Relaxed,
    ensures
        LiveInterval::inv(key, out), out.1 == prior.1,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { claim: None, seen: after, ..old(reader)@ }),
{
    live_parts_valid(key, prior);
    physical_parts_valid(key, prior.0);
    let tracked (parts, (writer, (parked, journal))) = changed;
    let ticket = reader@.ticket - 1;
    let i = key.index(ticket);
    let window = Window::from_parts(prior.0.0);
    assert(prior.0.1.0.contains_key(i));
    assert(parts.1.0.insert(i, prior.0.1.0[i]) =~= prior.0.1.0);
    if writer@.reserved {
        assert(window.head_ticket() <= ticket < window.end());
        distinct_slots(key, ticket, window.end());
    }
    let tracked next = finish_clear(key, parts, reader, prior.0.1.0[i].0, clear, start, after, emptied);
    physical_parts_valid(key, next);
    next.1.1.1.0.0.agree(reader);
    window.head.word().get_timestamp_monotonic(after, old(reader)@.seen);
    assemble(key, next, writer, parked, journal)
}


/// Raises the claimed reader's covering view while keeping the advertised head fixed.
pub(in crate::queues) proof fn retain_front_view<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, tracked seen: &ViewSeen,
) -> (tracked next: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, live), old(reader).id() == key.reader,
        old(reader)@.claimed(), seen@.contains(old(reader)@.seen),
    ensures
        LiveInterval::inv(key, next),
        next.0.0 == live.0.0, next.0.1.0 == live.0.1.0, next.0.1.1.1.0.1 == live.0.1.1.1.0.1,
        next.0.1.1.0 == live.0.1.1.0, next.0.1.1.1.1 == live.0.1.1.1.1,
        next.1 == live.1,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { seen: seen@, ..old(reader)@ }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (parked, journal))) = live;
    parts.1.1.1.0.0.agree(reader);
    let window = Window::from_parts(parts.0);
    let tracked next = advance_claim_view(key, parts, reader, seen);
    window.head.word().get_timestamp_monotonic(seen@, old(reader)@.seen);
    assemble(key, next, writer, parked, journal)
}


/// Parks the original unclaimed consumer fragment in an opened protocol.
///
/// The receipt records the parked reader and the progress it was parked with, and agrees
/// with the protocol's parking custody until `unpark_reader` consumes it.
pub(in crate::queues) proof fn park_reader<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>, tracked mut reader: PhysicalReader,
) -> (tracked out: (LiveParts<R, E, V>, ParkedReceipt))
    requires LiveInterval::inv(key, live), reader.id() == key.reader, !reader@.claimed(), !reader@.parked,
    ensures
        LiveInterval::inv(key, out.0),
        parked_reader(out.0.1.1.0) matches Some(parked) && parked.id() == reader.id()
            && parked@ == (super::ReaderProgress { parked: true, ..reader@ }),
        out.1.records(key.parking, key.reader, super::ReaderProgress { parked: true, ..reader@ }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (slot, journal))) = live;
    let tracked (words, (cells, (Ghost(publication), ((mut authority, Ghost(loan)), vacant)))) = parts;
    authority.agree(&reader);
    let ghost prior = reader@;
    authority.update(&mut reader, super::ReaderProgress { parked: true, ..prior });
    let tracked window = Window::unpack(words, key.window);
    assert(super::physical_valid(key, window, all_cells(cells, loan), publication, authority@, vacant));
    let tracked parts = pack_physical(key, window, cells, publication, authority, vacant, loan);
    let tracked (slot, receipt) = parked_park(slot, reader);
    (assemble(key, parts, writer, slot, journal), receipt)
}

/// Takes the parked consumer fragment out again for the holder of its parking receipt.
pub(in crate::queues) proof fn unpark_reader<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>, tracked receipt: ParkedReceipt,
) -> (tracked out: (LiveParts<R, E, V>, PhysicalReader))
    requires
        LiveInterval::inv(key, live), receipt.id() == key.parking,
        receipt.mark() matches Some(mark) && mark.reader == key.reader,
    ensures
        parked_reader(out.0.1.1.0).is_none(),
        LiveInterval::inv(key, out.0),
        out.1.id() == key.reader,
        out.1@ == (super::ReaderProgress { parked: false, ..receipt.mark().unwrap().progress }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (slot, journal))) = live;
    let tracked (words, (cells, (Ghost(publication), ((mut authority, Ghost(loan)), vacant)))) = parts;
    let tracked (slot, mut reader) = parked_unpark(slot, receipt);
    authority.agree(&reader);
    let ghost prior = reader@;
    authority.update(&mut reader, super::ReaderProgress { parked: false, ..prior });
    let tracked window = Window::unpack(words, key.window);
    assert(super::physical_valid(key, window, all_cells(cells, loan), publication, authority@, vacant));
    let tracked parts = pack_physical(key, window, cells, publication, authority, vacant, loan);
    (assemble(key, parts, writer, slot, journal), reader)
}

} // verus!
