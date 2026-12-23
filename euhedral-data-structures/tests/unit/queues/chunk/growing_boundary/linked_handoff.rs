// verus: proven
#![cfg(verus_keep_ghost)]
//! Shared tagged chunk setup and access to its byte tag for the checked clients.

use crate::queues::chunk::empty_slots::tagged_physical_cell_matches;
use crate::queues::chunk::link_clear::{LinkWord, expose_tagged_link_words};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::retirement::verus::{Cell, Record, TaggedLife, tagged_key};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::exchange::{Acquired, Exchange, Progress, claim_for};
use crate::queues::chunk::tagged_allocation::{
    TaggedInitialization, initialized_tagged, match_tagged_vacancy, project_initial_tag,
    tagged_vacancy_later,
};
use crate::queues::chunk::tagged_payload::physical::{PublicationParts, TaggedCell};
use crate::queues::chunk::{Chunk, EMPTY, LINK, TaggedSlot};
use crate::queues::verus::growing_physical::life::{Hold, Life, LifeKey, Reader};
use crate::queues::verus::growing_physical::shares::{distribute, guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::empty_tickets;
use crate::queues::verus::sp_credit::sees_latest;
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

pub(in crate::queues::chunk) proof fn begin_tagged_life(
    slots_seq: Seq<TaggedSlot<u64>>, tracked initial: TaggedInitialization<u64>, tracked seen: &mut ViewSeen,
    tracked owner: ChunkLease<u64>, first: int,
) -> (tracked out: (TaggedLife<u64>, GhostVar<Reader<Record<u64>, Cell<u64>>>, Frac<ChunkLease<u64>>))
    requires
        slots_seq == owner.chunk_value().slot_values(), slots_seq.len() == 2,
        initialized_tagged(slots_seq, initial.0, initial.1@), old(seen)@.contains(initial.1@),
    ensures
        final(seen)@.contains(old(seen)@),
        out.2.resource() == owner, out.2.frac() == remaining(2),
        out.0.valid(), out.0.key == guarded_key(
            tagged_key(slots_seq, first, final(seen)@, out.0.key.registry, out.1.id()), owner, out.2.id()),
        out.0.end == first, out.0.consumed == first, out.0.frozen.is_none(), out.0.floor == final(seen)@,
        out.1@.floor == final(seen)@, out.1@.hold == Hold::Free, out.1@.consumed == first,
        out.0.points[0] == initial.0[0].1, out.0.points[1] == initial.0[1].1,
        out.0.empties[0] == initial.0[0].2@.0, out.0.empties[1] == initial.0[1].2@.0,
{
    project_initial_tag(slots_seq, initial, 0);
    project_initial_tag(slots_seq, initial, 1);
    let tracked (mut slots, slot_view) = initial;
    let tracked (last_value, last_tag, Ghost(last_start)) = slots.tracked_remove(0);
    let tracked (link_cell, tag, Ghost(start)) = slots.tracked_remove(1);
    let tracked (item_cell, initial_seen) = ViewAt::new_incl(last_value, *seen);
    let tracked (link_payload, final_seen) = ViewAt::new_incl(link_cell, initial_seen);
    *seen = final_seen;
    let tracked mut raw = Map::tracked_empty();
    raw.tracked_insert(0usize, item_cell);
    raw.tracked_insert(1usize, link_payload);
    let tracked (consumer, vacant) = distribute(owner, raw, 2, seen);
    let tracked (instance, ticket) = empty_tickets(first);
    let tracked (reader_auth, reader) = GhostVarAuth::new(Reader {
        consumed: first, hold: Hold::Free, floor: seen@,
        lent: None::<Record<u64>>, taken: None::<Cell<u64>>,
    });
    let ghost key = guarded_key(tagged_key(slots_seq, first, seen@, instance.id(), reader.id()), owner, consumer.id());
    let tracked mut points = Map::tracked_empty();
    last_tag.get_timestamp_monotonic(seen@, slot_view@);
    tag.get_timestamp_monotonic(seen@, slot_view@);
    points.tracked_insert(0usize, last_tag);
    points.tracked_insert(1usize, tag);
    let ghost empty = Map::empty().insert(0usize, last_start.0).insert(1usize, start.0);
    ThreadView::contains_trans(seen@, final_seen@, old(seen)@);
    ThreadView::contains_trans(seen@, final_seen@, initial_seen@);
    assert(vacant.contains_key(0) && vacant.contains_key(1));
    match_tagged_vacancy(slots_seq, 0, item_cell, seen@);
    match_tagged_vacancy(slots_seq, 1, link_payload, seen@);
    assert forall |i: usize, e: Cell<u64>, a: ThreadView, b: ThreadView|
        #[trigger] (key.vacant)(i, e, a) && #[trigger] b.contains(a)
        implies (key.vacant)(i, e, b) by {
        tagged_vacancy_later(slots_seq, i, e.0, a, b);
        ThreadView::contains_trans(b, a, e.1.thread_view());
    }
    assert(key.sound());
    let tracked life = Life::begin(key, instance, ticket, reader_auth, vacant, points, empty);
    (life, reader, consumer)
}

/// Expose the first physical cell and its initial credit to the winning-ticket client.
pub(in crate::queues) proof fn first_life(
    tracked initial: TaggedInitialization<u64>, tracked seen: &mut ViewSeen, tracked owner: ChunkLease<u64>,
) -> (tracked out: (TaggedLife<u64>, Ghost<LifeKey<PublicationParts<u64>, TaggedCell<u64>, u8>>, Frac<ChunkLease<u64>>))
    requires
        owner.chunk_value().slot_values().len() == 2, old(seen)@.contains(initial.1@),
        initialized_tagged(owner.chunk_value().slot_values(), initial.0, initial.1@),
    ensures
        final(seen)@.contains(old(seen)@),
        out.2.resource() == owner, out.0.valid(), out.0.key == guarded_key(out.1@, owner, out.2.id()),
        out.1@.slots() == 2, out.1@.first == 0, out.1@.initial == final(seen)@,
        out.1@.cells[0] == TaggedSlot::<u64>::physical_cell(owner.chunk_value().slot_values()[0]),
        out.0.end == 0, out.0.consumed == 0, out.0.frozen.is_none(),
{
    let ghost slots = owner.chunk_value().slot_values();
    let tracked (life, reader, consumer) = begin_tagged_life(slots, initial, seen, owner, 0);
    tagged_physical_cell_matches(slots[0]);
    slots[0].bounded_word_is_tag();
    (life, Ghost(tagged_key(slots, 0, seen@, life.key.registry, reader.id())), consumer)
}
}
