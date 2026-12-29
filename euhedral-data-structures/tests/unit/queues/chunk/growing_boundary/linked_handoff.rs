// verus: proven
#![cfg(verus_keep_ghost)]
//! Shared tagged chunk setup and access to its byte tag for the checked clients.

use crate::queues::chunk::empty_slots::tagged_initialization_matches;
use crate::queues::chunk::link_clear::{LinkWord, expose_tagged_link_words};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::retirement::sealed::SlotRetirement;
use crate::queues::chunk::retirement::verus::growing::tagged_packet;
use crate::queues::chunk::retirement::verus::{Cell, Record, TaggedLife, tagged_key};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::exchange::{Acquired, Exchange, Progress, claim_for};
use crate::queues::chunk::tagged_allocation::TaggedVacantSlot;
use crate::queues::chunk::tagged_allocation::{
    TaggedInitialization, initialized_tagged, match_tagged_vacancy, project_initial_tag,
    tagged_vacancy_later,
};
use crate::queues::chunk::tagged_payload::physical::TaggedCell;
use crate::queues::chunk::{Chunk, EMPTY, LINK, TaggedSlot};
use crate::queues::verus::growing_physical::life::{Hold, Life, Reader};
use crate::queues::verus::growing_physical::shares::{distribute, guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::empty_tickets;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::atomic_weak::{LoadData, load_acquire};
use euhedral_weak_memory::thread_view::ViewSeen;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

#[verus_verify]
#[verus_spec(result =>
    with Tracked(shared): Tracked<&Exchange<Chunk<u64>, u8>>, Tracked(reader): Tracked<&mut Progress<Chunk<u64>, u8>>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(vacant): Ghost<nat>
        -> observed: (Tracked<Option<Acquired<Chunk<u64>, u8>>>, Ghost<LoadData>)
    requires
        slot.link_location() == shared.constant().prior.loc(),
        shared.constant().link == (|marker| TaggedSlot::<u64>::is_link(marker)),
        old(reader).id() == shared.constant().receiver, old(reader)@.is_none(),
        sees_latest(shared.constant().prior, old(view)@, vacant),
        shared.constant().prior.hist().get_value(vacant) == Some(TaggedSlot::<u64>::link_vacancy()),
    ensures
        TaggedSlot::<u64>::link_vacancy() == EMPTY, TaggedSlot::<u64>::is_link(LINK),
        final(view)@.contains(old(view)@), final(reader).id() == old(reader).id(),
        result == EMPTY || result == LINK,
        observed.0@.is_some() == (result == LINK),
        result == EMPTY ==> final(reader)@.is_none() && observed.1@.timestamp == vacant,
        result == EMPTY ==> load_acquire(shared.constant().prior, old(view)@, final(view)@,
            result, observed.1@.timestamp, observed.1@.message_view),
        observed.0@ matches Some((point, publication, link, token)) ==> {
            &&& final(reader)@ == Some((publication, point))
            &&& publication.recorded_by(point) && publication.marker() == LINK
            &&& link.receipt() == observed.1@ && link.acquired_from(&publication, final(view)@)
            &&& sees_latest(point, final(view)@, observed.1@.timestamp)
            &&& load_acquire(point, old(view)@, final(view)@, result, observed.1@.timestamp, observed.1@.message_view)
            &&& token.is_some() == shared.constant().marker.is_some()
            &&& token matches Some(found) ==> claim_for(found, shared.constant().marker.unwrap(), publication)
        },
    opens_invariants [shared.namespace()]
    no_unwind
)]
pub(in crate::queues) fn acquire_boundary_link(slot: &TaggedSlot<u64>) -> u8 {
    proof_decl! {
        expose_tagged_link_words(slot, LINK);
        assert forall |word| #[trigger] (shared.constant().link)(word) implies word == LINK by {
            expose_tagged_link_words(slot, word);
        };
        TaggedSlot::<u64>::physical_is_link_word(*slot);
        let tracked handoff;
        let ghost read;
    }
    let word = {
        proof_with! { Tracked(shared), Tracked(reader), Tracked(view), Ghost(vacant)
        => (Tracked(handoff), Ghost(read)) }
        slot.state.acquire_boundary::<Chunk<u64>>()
    };
    proof_with! { |= (Tracked(handoff), Ghost(read)) }
    word
}

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

/// Separate each original payload permission from its tag without losing the initial view.
proof fn separate_tags(
    tracked slots: Map<usize, TaggedVacantSlot<u64>>, count: nat, tracked seen: &mut ViewSeen,
) -> (tracked out: (Map<usize, TaggedCell<u64>>, Map<usize, AtomicPointsTo<u8>>))
    requires count <= usize::MAX, forall |i: usize| i < count ==> #[trigger] slots.contains_key(i),
    ensures
        final(seen)@.contains(old(seen)@),
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < count,
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < count,
        forall |i: usize| i < count ==> (#[trigger] out.0[i]).value() == slots[i].0
            && final(seen)@.contains(out.0[i].thread_view()),
        forall |i: usize| i < count ==> #[trigger] out.1[i] == slots[i].1,
    decreases count,
{
    if count == 0 {
        ThreadView::contains_refl(seen@);
        return (Map::tracked_empty(), Map::tracked_empty());
    }
    let last = (count - 1) as usize;
    let tracked mut rest = slots;
    let tracked (value, tag, _) = rest.tracked_remove(last);
    let tracked (mut cells, mut tags) = separate_tags(rest, last as nat, seen);
    let ghost before = seen@;
    let tracked (cell, joined) = ViewAt::new_incl(value, *seen);
    *seen = joined;
    ThreadView::contains_trans(joined@, before, old(seen)@);
    let ghost prior = cells;
    cells.tracked_insert(last, cell);
    tags.tracked_insert(last, tag);
    assert forall |i: usize| i < count implies (#[trigger] cells[i]).value() == slots[i].0
        && joined@.contains(cells[i].thread_view()) by {
        if i < last {
            ThreadView::contains_trans(joined@, before, prior[i].thread_view());
        }
    }
    (cells, tags)
}

pub(in crate::queues::chunk) proof fn begin_tagged_life(
    slots_seq: Seq<TaggedSlot<u64>>, tracked initial: TaggedInitialization<u64>, tracked seen: &mut ViewSeen,
    tracked owner: ChunkLease<u64>, first: int,
) -> (tracked out: (TaggedLife<u64>, GhostVar<Reader<Record<u64>, Cell<u64>>>, Frac<ChunkLease<u64>>))
    requires
        slots_seq == owner.chunk_value().slot_values(), 2 <= slots_seq.len() <= usize::MAX,
        initialized_tagged(slots_seq, initial.0, initial.1@), old(seen)@.contains(initial.1@),
    ensures
        final(seen)@.contains(old(seen)@),
        out.2.resource() == owner, out.2.frac() == remaining(slots_seq.len()),
        out.0.valid(), out.0.key == guarded_key(
            tagged_key(slots_seq, first, final(seen)@, out.0.key.registry, out.1.id()), owner, out.2.id()),
        out.0.end == first, out.0.consumed == first, out.0.frozen.is_none(), out.0.floor == final(seen)@,
        out.1@.floor == final(seen)@, out.1@.hold == Hold::Free, out.1@.consumed == first,
        forall |i: usize| i < slots_seq.len() ==> #[trigger] out.0.points[i] == initial.0[i].1,
        forall |i: usize| i < slots_seq.len() ==> #[trigger] out.0.empties[i] == initial.0[i].2@.0,
{
    let count = slots_seq.len();
    assert forall |i: usize| i < count implies #[trigger] initial.0.contains_key(i) by {
        project_initial_tag(slots_seq, initial, i);
    }
    let tracked (raw, points) = separate_tags(initial.0, count, seen);
    let ghost split = seen@;
    let tracked (consumer, vacant) = distribute(owner, raw, count, seen);
    let tracked (instance, ticket) = empty_tickets(first);
    let tracked (reader_auth, reader) = GhostVarAuth::new(Reader {
        consumed: first, hold: Hold::Free, floor: seen@,
        lent: None::<Record<u64>>, taken: None::<Cell<u64>>,
    });
    let ghost key = guarded_key(tagged_key(slots_seq, first, seen@, instance.id(), reader.id()), owner, consumer.id());
    let ghost empty = Map::new(points.dom(), |i: usize| initial.0[i].2@.0);
    ThreadView::contains_trans(seen@, split, old(seen)@);
    ThreadView::contains_trans(seen@, old(seen)@, initial.1@);
    assert forall |i: usize| #[trigger] vacant.contains_key(i) implies
        (key.vacant)(i, vacant[i], seen@) by {
        project_initial_tag(slots_seq, initial, i);
        ThreadView::contains_trans(seen@, split, raw[i].thread_view());
        match_tagged_vacancy(slots_seq, i, raw[i], seen@);
    }
    assert forall |i: usize| #[trigger] points.contains_key(i) implies {
        &&& points[i].loc() == key.cells[i as int]
        &&& crate::queues::verus::front_history::front_history(points[i], empty[i], key.empty, None)
        &&& crate::queues::verus::growing_physical::life::seen_at(points[i], key.initial, empty[i])
        &&& key.initial.contains(points[i].hist().thread_view(empty[i]))
        &&& points[i].covers_messages(empty[i], key.initial)
    } by {
        project_initial_tag(slots_seq, initial, i);
        points[i].get_timestamp_monotonic(seen@, initial.1@);
        ThreadView::contains_trans(seen@, initial.1@, initial.0[i].2@.1);
        points[i].covers_initial(empty[i], EMPTY, initial.0[i].2@.1, key.initial);
    }
    assert forall |i: usize, e: Cell<u64>, a: ThreadView, b: ThreadView|
        #[trigger] (key.vacant)(i, e, a) && #[trigger] b.contains(a)
        implies (key.vacant)(i, e, b) by {
        tagged_vacancy_later(slots_seq, i, e.0, a, b);
        ThreadView::contains_trans(b, a, e.1.0.thread_view());
    }
    assert(key.sound());
    let tracked life = Life::begin(key, instance, ticket, reader_auth, vacant, points, empty);
    (life, reader, consumer)
}

/// Reuse the same startup and terminal operations as a growing chunk.
/// Each empty pair is ready for the automatic in-place scan.
pub(in crate::queues) proof fn fresh_pair(
    tracked owner: ChunkLease<u64>, tracked start: TaggedInitialization<u64>,
) -> (tracked out: (ChunkLease<u64>, (<TaggedSlot<u64> as SlotRetirement>::Terminal, ViewSeen)))
    requires
        owner.chunk_value().slot_values().len() == 2,
        TaggedSlot::<u64>::slots_initialized(owner.chunk_value().slot_values(), start),
    ensures
        out.0 == owner,
        TaggedSlot::<u64>::suffix(owner.chunk_value().slot_values(), out.1.0, 0, out.1.1@),
        TaggedSlot::<u64>::items(out.1.0).dom().is_empty(),
{
    let slots = owner.chunk_value().slot_values();
    tagged_initialization_matches(slots, start);
    let tracked mut seen = start.1;
    ThreadView::contains_refl(seen@);
    let tracked (life, reader, share) = begin_tagged_life(slots, start, &mut seen, owner, 0);
    life.reader.agree(&reader);
    assert(life.hold() is Free);
    assert(life.loaned_word.is_none());
    assert forall |p: int| #[trigger] life.records.contains_key(p) implies false by {
        assert(life.marks.contains_key(p));
    };
    assert(life.records.dom().is_empty());
    let tracked (lease, packet) = tagged_packet(slots, life, None, share, seen);
    (lease, (packet, seen))
}
}

pub(in crate::queues) mod claimed;
