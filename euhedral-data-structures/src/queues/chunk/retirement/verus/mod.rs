// verus: proven
//! Recover a tagged predecessor's vacant slots at the consumer's LINK read.

pub(in crate::queues) mod bounded;
pub(in crate::queues) mod chain;
pub(in crate::queues) mod generation;
pub(in crate::queues::chunk) mod growing;
pub(in crate::queues) mod single;
pub(in crate::queues) mod single_chain;

use crate::queues::chunk::TaggedSlot;
use crate::queues::chunk::empty_slots::tagged_vacancy_but_matches;
use crate::queues::chunk::link_clear::LinkWord;
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::{LinkHandoff, LinkPublication};
use crate::queues::chunk::tagged_allocation::{
    LinkPayload, TaggedInitialization, add_tagged_vacancy, no_tagged_vacancy, tagged_vacancy,
    tagged_vacancy_later, take_tagged_vacancy, vacancy_but_one, vacant_tagged_except,
};
use crate::queues::chunk::tagged_payload::physical::{PublicationParts, TaggedCell, records};
use crate::queues::chunk::{Chunk, EMPTY, FULL, LINK};
use crate::queues::verus::front_history::{FrontMessage, visible_front};
use crate::queues::verus::growing_physical::life::{Hold, Life, LifeKey, Reader};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, load_acquire};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::tokens::InstanceId;

use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::verus::growing_physical::shares::{Guarded, guarded_key, recover, remaining};
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues::chunk) type Record<T> = Guarded<PublicationParts<T>, ChunkLease<T>>;
pub(in crate::queues::chunk) type Cell<T> = Guarded<TaggedCell<T>, ChunkLease<T>>;
pub(in crate::queues::chunk) type TaggedLife<T> = Life<Record<T>, Cell<T>, u8>;

pub(in crate::queues::chunk) open spec fn tagged_key<T>(
    slots: Seq<TaggedSlot<T>>, first: int, initial: ThreadView, registry: InstanceId, reader: Loc,
) -> LifeKey<PublicationParts<T>, TaggedCell<T>, u8> {
    LifeKey {
        cells: Seq::new(slots.len(), |i: int| slots[i].state.loc()),
        first, initial, registry, reader, empty: EMPTY, full: |word| word == FULL, link: LINK,
        vacant: |i, cell, seen| tagged_vacancy(slots, i, cell, seen),
        records: |i, record, point, msg| records(slots, i, record, point, msg),
        link_records: |i, record: PublicationParts<T>, point: AtomicPointsTo<u8>, msg: FrontMessage<u8>| {
            &&& tagged_vacancy(slots, i, record.0, msg.message)
            &&& record.1@.1 == point.loc() && point.loc() == slots[i as int].state.loc()
            &&& record.1@.0.order == Ordering::Release && msg.word == LINK
            &&& record.1@.0.timestamp == msg.stamp && record.1@.0.message_view == msg.message
        },
    }
}

spec fn pending(len: nat, link: usize, end: nat) -> spec_fn(usize) -> bool {
    |i: usize| i == link || end <= i < len
}

spec fn ready<T>(
    slots: Seq<TaggedSlot<T>>, cells: Map<usize, TaggedCell<T>>, tags: Map<usize, AtomicPointsTo<u8>>,
    stamps: Map<usize, nat>, seen: ThreadView, i: usize,
) -> bool {
    &&& cells.contains_key(i) && tags.contains_key(i) && stamps.contains_key(i)
    &&& tagged_vacancy(slots, i, cells[i], seen)
    &&& tags[i].loc() == slots[i as int].state.loc()
    &&& tags[i].hist().get_value(stamps[i]) == Some(EMPTY)
    &&& sees_latest(tags[i], seen, stamps[i])
    &&& seen.contains(tags[i].hist().thread_view(stamps[i]))
    &&& tags[i].covers_messages(stamps[i], seen)
}

/// Join each retired payload with its own EMPTY history, leaving the LINK cell out.
proof fn collect<T>(
    slots: Seq<TaggedSlot<T>>, link: usize, end: nat,
    tracked cells: Map<usize, TaggedCell<T>>, tracked tags: Map<usize, AtomicPointsTo<u8>>,
    stamps: Map<usize, nat>, tracked seen: ViewSeen,
) -> (tracked rest: TaggedInitialization<T>)
    requires
        link < slots.len(), end <= slots.len(), slots.len() <= usize::MAX,
        forall |i: usize| i < end && i != link ==> #[trigger] ready(slots, cells, tags, stamps, seen@, i),
    ensures vacant_tagged_except(slots, rest, pending(slots.len(), link, end)), rest.1@ == seen@,
    decreases end,
{
    if end == 0 {
        assert(pending(slots.len(), link, end) =~= (|i: usize| i < slots.len()));
        return no_tagged_vacancy(slots, seen);
    }
    let i = (end - 1) as usize;
    let before = pending(slots.len(), link, i as nat);
    if i == link {
        assert(pending(slots.len(), link, end) =~= before);
        return collect(slots, link, i as nat, cells, tags, stamps, seen);
    }
    assert(ready(slots, cells, tags, stamps, seen@, i));
    let ghost before_cells = cells;
    let ghost before_tags = tags;
    let tracked mut cells = cells;
    let tracked mut tags = tags;
    let tracked cell = cells.tracked_remove(i);
    let tracked point = tags.tracked_remove(i);
    assert forall |j: usize| j < i && j != link implies
        #[trigger] ready(slots, cells, tags, stamps, seen@, j) by {
        assert(ready(slots, before_cells, before_tags, stamps, seen@, j));
    };
    let tracked rest = collect(slots, link, i as nat, cells, tags, stamps, seen);
    let tracked payload = take_tagged_vacancy(slots, i, cell, seen@, seen);
    assert(pending(slots.len(), link, end) =~= (|j: usize| before(j) && j != i));
    add_tagged_vacancy(slots, rest, before, i, payload, point, stamps[i], seen)
}

pub(in crate::queues::chunk) proof fn read_tagged_link<T>(
    slots: Seq<TaggedSlot<T>>, tracked life: TaggedLife<T>,
    tracked reader: &GhostVar<Reader<Record<T>, Cell<T>>>, tracked owner: &Frac<ChunkLease<T>>,
    tracked publication: &LinkPublication<Chunk<T>, u8>, tracked acquired: &LinkHandoff<Chunk<T>>,
    start: ThreadView, tracked seen: ViewSeen,
) -> (tracked out: (TaggedInitialization<T>, LinkPayload<T>, AtomicPointsTo<u8>, Frac<ChunkLease<T>>))
    requires
        life.valid(), owner.resource().chunk_value().slot_values() == slots, owner.frac() == remaining(slots.len()),
        life.key == guarded_key(
            tagged_key(slots, life.key.first, life.key.initial, life.key.registry, reader.id()), owner.resource(), owner.id()),
        reader@.hold == Hold::Free, start.contains(reader@.floor),
        acquired.receipt().order == Ordering::Acquire,
        acquired.acquired_from(publication, seen@), publication.marker() == LINK,
        publication.recorded_by(life.points[life.key.index(reader@.consumed)]),
        load_acquire(life.points[life.key.index(reader@.consumed)], start, seen@, LINK,
            acquired.receipt().timestamp, acquired.receipt().message_view),
        forall |i: usize| i < slots.len() && i != life.key.index(reader@.consumed)
            ==> start.contains(#[trigger] life.points[i].hist().thread_view(life.empties[i])),
    ensures
        out.3.valid(owner.id(), 1 as real - owner.frac()),
        life.consumed == reader@.consumed, life.frozen == Some(life.consumed),
        out.2 == life.points[life.key.index(life.consumed)],
        out.2.loc() == slots[life.key.index(life.consumed) as int].link_location(),
        TaggedSlot::<T>::link_vacancy() == EMPTY,
        sees_latest(out.2, seen@, acquired.receipt().timestamp),
        out.2.covers_messages(acquired.receipt().timestamp, seen@),
        TaggedSlot::<T>::slots_vacant_but(slots, out.0, life.key.index(life.consumed)),
        TaggedSlot::<T>::vacancy_view(out.0) == seen@,
        TaggedSlot::<T>::link_cell_vacant(slots, life.key.index(life.consumed), out.1),
{
    life.agree_reader(reader);
    let ghost link = life.key.index(life.consumed);
    life.key.index_is_mod(life.consumed);
    assert(link < slots.len());
    life.slot_words(link);
    let ghost key = tagged_key(slots, life.key.first, life.key.initial, life.key.registry, reader.id());
    let tracked guarded = life.read_link(reader, acquired.receipt(), start, seen@, LINK);
    visible_front(guarded.points[link], guarded.empties[link], EMPTY, guarded.message, seen@, seen@);
    assert forall |i: usize, e: TaggedCell<T>, a: ThreadView, b: ThreadView|
        #[trigger] (key.vacant)(i, e, a) && #[trigger] b.contains(a)
        implies (key.vacant)(i, e, b) by {
        tagged_vacancy_later(slots, i, e, a, b);
    }
    let tracked (recovered, handoff) = recover(key, owner, seen, guarded);
    let tracked mut points = handoff.points;
    let tracked tag = points.tracked_remove(link);
    assert forall |i: usize| i < slots.len() && i != link implies
        #[trigger] ready(slots, handoff.rest, points, life.empties, seen@, i) by {
        assert(life.empties.contains_key(i));
        life.slot_words(i);
        assert(handoff.rest.contains_key(i));
        assert(guarded.rest.contains_key(i));
        assert(tagged_vacancy(slots, i, handoff.rest[i], seen@));
        assert(points.contains_key(i) && points[i] == life.points[i]);
        assert(points[i].loc() == slots[i as int].state.loc());
        assert(points[i].hist().get_value(life.empties[i]) == Some(EMPTY));
        assert(points[i].hist().is_max_timestamp(life.empties[i]));
        ThreadView::contains_trans(seen@, start, life.floor);
        life.points[i].get_timestamp_monotonic(seen@, life.floor);
        life.points[i].covers_later(life.empties[i], life.floor, seen@);
        assert(sees_latest(points[i], seen@, life.empties[i]));
        ThreadView::contains_trans(seen@, start, life.points[i].hist().thread_view(life.empties[i]));
    };
    let tracked rest = collect(slots, link, slots.len(), handoff.rest, points, life.empties, seen);
    vacancy_but_one(slots, rest, pending(slots.len(), link, slots.len()), link);
    let tracked cell = take_tagged_vacancy(slots, link, handoff.link.0, handoff.message.message, seen);
    tagged_vacancy_but_matches(slots, rest, link, cell);
    (rest, cell, tag, recovered)
}
}
