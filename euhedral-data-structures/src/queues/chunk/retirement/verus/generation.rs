// verus: proven
//! Recover a terminal packet and successor directly from the live generation entry.

use super::super::sealed::SlotRetirement;
use super::growing::{compact_packet, tagged_packet};
use crate::queues::chunk::empty_slots::expose_tagged_cell_vacant;
use crate::queues::chunk::front_selection::Marker;
use crate::queues::chunk::link_clear::{
    expose_compact_link_constants, expose_tagged_link_constants,
};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::slot_link::returned::{
    Payload, expose_compact_accepts, expose_compact_item, expose_tagged_accepts, expose_tagged_item,
};
use crate::queues::chunk::tagged_allocation::match_tagged_vacancy;
use crate::queues::chunk::{
    Chunk, CompactPointer, LINK, LINK_ADDRESS, PointerSlot, SlotStorage, TaggedSlot,
};
use crate::queues::queue_utils::RESIZING;
use crate::queues::sp_access::verus::multi_producer::head_cover::view_covers_tail;
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor, FrozenLinkHandoff, GenEntry, GenEntryParts, Key, LiveKey, LiveLease, LiveSlots,
    LiveState, all_gen_fixed_map, gen_entry_valid, gen_entry_valid_fields, gen_frozen,
    gen_intervals_valid, live_inv, pub_valid, tail_views_monotone_at,
};
use crate::queues::sp_access::verus::multi_producer::observations;
use crate::queues::verus::growing_physical::cleanup::{FinalLink, quiescent, settled};
use crate::queues::verus::growing_physical::life::Life;
use crate::queues::verus::growing_physical::shares::{guarded_key, lends, remaining};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) trait FinalSlot<T>: SlotStorage<T> + SlotRetirement<Item = T> {
    spec fn marker() -> spec_fn(Marker<Self>) -> bool;

    proof fn link_vacancy_for_scan(
        slots: Seq<Self>, key: Key<Self>, i: usize, word: Marker<Self>,
        tracked cell: ViewAt<Self::LinkCell>, seen: ThreadView,
    ) -> (tracked vacancy: Self::Vacancy)
        requires
            Self::accepts(key, slots), i < slots.len(),
            Self::is_link(word), Self::link_cell_vacant(slots, i, cell.value()),
            seen.contains(cell.thread_view()),
        ensures
            (Self::marker())(word), !(key.full)(word), word != key.empty,
            (key.vacant)(i, vacancy, seen);

    proof fn finish_slots(
        slots: Seq<Self>, key: Key<Self>,
        tracked life: LiveSlots<T, Self>,
        tracked link: Option<FinalLink<Self::Vacancy, Marker<Self>, LiveLease<T, Self>>>,
        tracked reader: Frac<LiveLease<T, Self>>, tracked seen: ViewSeen,
    ) -> (tracked out: (LiveLease<T, Self>, Self::Terminal))
        requires
            Self::accepts(key, slots), quiescent(Self::marker(), life, link, seen@),
            life.key == guarded_key(key, reader.resource(), reader.id()),
            reader.frac() == remaining(slots.len()),
        ensures
            out.0 == reader.resource(),
            Self::suffix(slots, out.1, 0, seen@),
            Self::items(out.1).dom() == life.records.dom(),
            forall |p: int| #[trigger] life.records.contains_key(p) ==>
                Self::items(out.1)[p] == Self::item(life.records[p].0);
}

impl<T> FinalSlot<T> for TaggedSlot<T> {
    open spec fn marker() -> spec_fn(u8) -> bool {
        |word: u8| word == LINK
    }

    proof fn link_vacancy_for_scan(
        slots: Seq<Self>, key: Key<Self>, i: usize, word: u8,
        tracked cell: ViewAt<Self::LinkCell>, seen: ThreadView,
    ) -> (tracked vacancy: Self::Vacancy) {
        expose_tagged_accepts(key, slots);
        expose_tagged_link_constants::<T>(word);
        expose_tagged_cell_vacant(slots, i, cell.value());
        match_tagged_vacancy(slots, i, cell, seen);
        cell
    }

    proof fn finish_slots(
        slots: Seq<Self>, key: Key<Self>,
        tracked life: LiveSlots<T, Self>,
        tracked link: Option<FinalLink<Self::Vacancy, u8, LiveLease<T, Self>>>,
        tracked reader: Frac<LiveLease<T, Self>>, tracked seen: ViewSeen,
    ) -> (tracked out: (LiveLease<T, Self>, Self::Terminal)) {
        expose_tagged_accepts(key, slots);
        let ghost old_life = life;
        let tracked (owner, packet) = tagged_packet(slots, life, link, reader, seen);
        assert forall |p: int| #[trigger] old_life.records.contains_key(p) implies
            Self::items(packet)[p] == Self::item(old_life.records[p].0) by {
            expose_tagged_item::<T>(old_life.records[p].0);
        };
        (owner, packet)
    }
}

impl<T: CompactPointer> FinalSlot<T> for PointerSlot<T> {
    open spec fn marker() -> spec_fn(*mut u8) -> bool {
        |word: *mut u8| word.addr() == LINK_ADDRESS
    }

    proof fn link_vacancy_for_scan(
        slots: Seq<Self>, key: Key<Self>, i: usize, word: *mut u8,
        tracked cell: ViewAt<Self::LinkCell>, seen: ThreadView,
    ) -> (tracked vacancy: Self::Vacancy) {
        expose_compact_accepts(key, slots);
        expose_compact_link_constants::<T>(word);
        ()
    }

    proof fn finish_slots(
        slots: Seq<Self>, key: Key<Self>,
        tracked life: LiveSlots<T, Self>,
        tracked link: Option<FinalLink<Self::Vacancy, *mut u8, LiveLease<T, Self>>>,
        tracked reader: Frac<LiveLease<T, Self>>, tracked seen: ViewSeen,
    ) -> (tracked out: (LiveLease<T, Self>, Self::Terminal)) {
        expose_compact_accepts(key, slots);
        let ghost old_life = life;
        let tracked (owner, packet) = compact_packet(slots, key, life, link, reader, seen);
        assert forall |p: int| #[trigger] old_life.records.contains_key(p) implies
            Self::items(packet)[p] == Self::item(old_life.records[p].0) by {
            expose_compact_item::<T>(old_life.records[p].0);
        };
        (owner, packet)
    }
}

pub(in crate::queues) type ChainWord<T, S> = (
    ChunkLease<T, S>, AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>,
);
pub(in crate::queues) type Recovered<T, S> = (
    ChainWord<T, S>, <S as SlotRetirement>::Terminal, Ghost<Option<nat>>,
);

pub(in crate::queues) open spec fn entry<T, S: SlotStorage<T>>(
    state: LiveState<T, S>, g: nat,
) -> GenEntry<T, S> {
    GenEntry::from_parts(state.generations[g])
}

pub(in crate::queues) open spec fn tip<T, S: SlotStorage<T>>(state: LiveState<T, S>) -> nat {
    state.ledger@.generation_at(state.tails@.tip())
}

/// Cleanup accounts for published tickets up to the settled tail.
/// No producer may still be filling an unread ticket.
pub(in crate::queues) open spec fn published_interval<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, seen: ThreadView,
) -> bool {
    let c = state.consumer_auth@;
    let last = state.tails@.tip();
    &&& live_inv(key, state)
    &&& forall |p: int| c.gen_consumed <= p && 2 * (p + 1) <= state.tails@.positions()[last] ==> {
        &&& #[trigger] state.pub_table@.contains_key(p)
        &&& seen.contains(state.pub_table@[p].3)
    }
}

/// The last owner sees the settled tail and every offer between the
/// consumer and that tail. A claimed ticket alone cannot justify cleanup.
/// The active reader has returned any borrow and kept its last handoff.
pub(in crate::queues) open spec fn final_access<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, seen: ThreadView,
) -> bool {
    let c = state.consumer_auth@;
    let last = state.tails@.tip();
    let first = entry(state, c.gen_stamp);
    let life = Life::from_parts(first.life.unwrap());
    &&& published_interval(key, state, seen)
    &&& !key.words.bounded()
    &&& state.tail.hist().value(last) & RESIZING == 0
    &&& seen.contains(key.base)
    &&& seen.contains(state.tail.hist().thread_view(last))
    &&& state.generations.contains_key(c.gen_stamp)
    &&& life.hold() is Free && seen.contains(life.floor)
    &&& (state.generations.contains_key(key.first_gen) && c.gen_stamp <= key.first_gen ==>
        seen.contains(entry(state, key.first_gen).fixed@.owner.1@.initialized_at()))
}

/// Acquiring the last tail covers every earlier chunk installation.
/// Each installation in turn covers publication of its incoming link.
#[verifier::spinoff_prover]
proof fn installation_visible<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView,
)
    requires
        final_access(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
    ensures ({
        let e = entry(state, g);
        &&& seen.contains(state.tail.hist().thread_view(e.fixed@.born_tail_stamp))
        &&& (e.link_handoff matches Some(h) ==>
            seen.contains(FrozenLinkHandoff::from_parts(h).publication@.receipt().message_view))
    }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let tails = state.tails@;
    tails.positions_cover(state.tail);
    assert(gen_entry_valid(key, state, g));
    let e = entry(state, g);
    let born = e.fixed@.born_tail_stamp;
    assert(tails.positions().contains_key(born));
    assert(state.tail.hist().contains_timestamp(born));
    tail_views_monotone_at(tails, state.tail, born, tails.tip());
    ThreadView::contains_trans(seen, state.tail.hist().thread_view(tails.tip()), state.tail.hist().thread_view(born));
    if let Some(h) = e.link_handoff {
        let handoff = FrozenLinkHandoff::from_parts(h);
        assert(state.staged_next.is_none());
        assert(state.generations.contains_key(handoff.next_gen));
        assert(gen_entry_valid(key, state, handoff.next_gen));
        let next = entry(state, handoff.next_gen).fixed@.born_tail_stamp;
        assert(tails.positions().contains_key(next));
        assert(state.tail.hist().contains_timestamp(next));
        tail_views_monotone_at(tails, state.tail, next, tails.tip());
        ThreadView::contains_trans(seen, state.tail.hist().thread_view(tails.tip()), state.tail.hist().thread_view(next));
        ThreadView::contains_trans(seen, state.tail.hist().thread_view(next), handoff.publication@.receipt().message_view);
    }
}

/// The surviving reservation mark carries a tail observation that
/// already covers this ticket. Later tail positions cannot be smaller.
#[verifier::spinoff_prover]
proof fn reserved_before_last_tail<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, p: int,
)
    requires
        gen_entry_valid(key, state, g),
        state.tails@.valid(state.tail),
        entry(state, g).life.is_some(),
        ({
            let life = Life::from_parts(entry(state, g).life.unwrap());
            &&& life.marks.contains_key(p)
            &&& life.frozen != Some(p)
        }),
    ensures
        2 * (p + 1) <= state.tails@.positions()[state.tails@.tip()],
{
    reveal(gen_entry_valid_fields);
    let life = Life::from_parts(entry(state, g).life.unwrap());
    let tails = state.tails@;
    let stamp = choose |t: nat| #[trigger] tails.positions().contains_key(t)
        && 2 * (p + 1) <= tails.positions()[t]
        && view_covers_tail(
            tails, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            life.marks[p]@.granted, t,
        );
    tails.positions_cover(state.tail);
    assert(tails.positions().contains_key(stamp));
    assert(state.tail.hist().contains_timestamp(stamp));
    assert(stamp <= tails.tip());
    if stamp < tails.tip() {
        assert(tails.positions()[stamp] < tails.positions()[tails.tip()]);
    }
}

/// A reservation covers this data ticket before the last tail. The
/// consumer of the first remaining generation has not passed it.
#[verifier::spinoff_prover]
proof fn unread_ticket_bounds<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView, p: int,
)
    requires
        published_interval(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        ({
            let life = Life::from_parts(entry(state, g).life.unwrap());
            &&& life.live(p) && life.frozen != Some(p)
            &&& life.hold() is Free && seen.contains(life.floor)
        }),
    ensures
        state.consumer_auth@.gen_consumed <= p,
        2 * (p + 1) <= state.tails@.positions()[state.tails@.tip()],
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    let e = entry(state, g);
    let c = state.consumer_auth@;
    let life = Life::from_parts(e.life.unwrap());
    let full = life.with_link_word(e.link_point@);
    assert(gen_entry_valid(key, state, g));
    assert(full.valid());
    assert(full.marks.contains_key(p));
    assert(life.marks.contains_key(p));
    if c.gen_stamp < g {
        let ce = entry(state, c.gen_stamp);
        let front = Life::from_parts(ce.life.unwrap()).with_link_word(ce.link_point@);
        assert(gen_entry_valid(key, state, c.gen_stamp));
        assert(front.valid());
        assert(gen_frozen(ce) matches Some(fr) && fr <= e.fixed@.key.first);
        let crossing = gen_frozen(ce).unwrap();
        assert(front.frozen == Some(crossing));
        assert(front.consumed <= crossing);
        assert(e.fixed@.key.first <= life.consumed);
    }
    assert(c.gen_consumed <= p);
    reserved_before_last_tail(key, state, g, p);
}

/// A ticket cannot belong to two generations. The slot at a link
/// does not count as a data slot in the earlier generation.
#[verifier::spinoff_prover]
proof fn publication_owner<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView, p: int,
)
    requires
        published_interval(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        ({
            let life = Life::from_parts(entry(state, g).life.unwrap());
            &&& life.live(p) && life.frozen != Some(p)
            &&& life.hold() is Free && seen.contains(life.floor)
        }),
    ensures
        state.pub_table@.contains_key(p), state.pub_table@[p].0 == g,
        seen.contains(state.pub_table@[p].3),
{
    unread_ticket_bounds(key, state, g, seen, p);
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    reveal(pub_valid);
    let e = entry(state, g);
    let life = Life::from_parts(e.life.unwrap());
    let full = life.with_link_word(e.link_point@);
    assert(gen_entry_valid(key, state, g));
    assert(full.valid());
    assert(full.marks.contains_key(p));
    assert(life.marks.contains_key(p));
    assert(state.pub_table@.contains_key(p));
    let owner = state.pub_table@[p].0;
    assert(state.generations.contains_key(owner));
    let other = entry(state, owner);
    assert(other.fixed@.key.first <= p);
    assert(gen_frozen(other) matches Some(fr) ==> p < fr);
    if g < owner {
        assert(gen_frozen(e) matches Some(fr) && p < fr <= other.fixed@.key.first);
    }
    if owner < g {
        assert(gen_frozen(other) matches Some(fr) && fr <= e.fixed@.key.first);
    }
    assert(owner == g);
}

/// The owner published the item or the consumer put it back after
/// a refused transfer. Both publication paths carry the right view.
#[verifier::spinoff_prover]
proof fn ticket_visible<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView, p: int,
)
    requires
        published_interval(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        ({
            let life = Life::from_parts(entry(state, g).life.unwrap());
            &&& life.live(p) && life.frozen != Some(p)
            &&& life.hold() is Free && seen.contains(life.floor)
        }),
    ensures ({
        let life = Life::from_parts(entry(state, g).life.unwrap());
        &&& life.state(p) is Published
        &&& life.message(p) matches Some(m) && seen.contains(m.message)
    }),
{
    publication_owner(key, state, g, seen, p);
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(pub_valid);
    let e = entry(state, g);
    let life = Life::from_parts(e.life.unwrap());
    let full = life.with_link_word(e.link_point@);
    assert(gen_entry_valid(key, state, g));
    assert(full.valid());
    assert(full.marks.contains_key(p));
    assert(life.marks.contains_key(p));
    assert(!(life.state(p) is Claimed));
    assert(!full.state(p).at_link());
    assert(life.state(p) is Published);
    let i = life.key.index(p);
    let msg = life.message(p).unwrap();
    let released = state.pub_table@[p].3;
    assert(full.messages[i] == Some(msg));
    if released.contains(msg.message) {
        ThreadView::contains_trans(seen, released, msg.message);
    } else {
        assert(p == life.consumed);
        ThreadView::contains_trans(seen, life.floor, msg.message);
    }
}

pub(in crate::queues) open spec fn next_generation<T, S: SlotStorage<T>>(
    state: LiveState<T, S>, g: nat,
) -> Option<nat> {
    match entry(state, g).link_handoff {
        Some(h) => Some(FrozenLinkHandoff::from_parts(h).next_gen),
        None => None,
    }
}

pub(in crate::queues) open spec fn link_target<T, S: SlotStorage<T>>(
    state: LiveState<T, S>, g: nat, point: AtomicPointsTo<*mut Chunk<T, S>>,
    stamp: Ghost<nat>, seen: ThreadView,
) -> bool {
    let lease = entry(state, g).fixed@.owner.1@;
    &&& point.loc() == lease.chunk_value().successor_location()
    &&& point.hist().is_max_timestamp(stamp@)
    &&& point.get_timestamp(seen) matches Some(t) && stamp@ <= t
    &&& match next_generation(state, g) {
        None => {
            &&& g == tip(state)
            &&& point.hist().value(stamp@) == ptr::null_mut::<Chunk<T, S>>()
        },
        Some(next) => {
            &&& state.generations.contains_key(next) && g < next <= tip(state)
            &&& point.hist().value(stamp@) == entry(state, next).fixed@.pointer
            &&& forall |j: nat| #[trigger] state.generations.contains_key(j) && g < j ==> next <= j
        },
    }
}

#[verifier::opaque]
pub(in crate::queues) open spec fn complete_entry<T, S: FinalSlot<T>>(
    state: LiveState<T, S>, g: nat, out: Recovered<T, S>, seen: ThreadView,
) -> bool {
    let e = entry(state, g);
    let life = Life::from_parts(e.life.unwrap());
    let (lease, point, stamp) = out.0;
    &&& (state.consumer_auth@.gen_stamp < g ==> life.consumed == e.fixed@.key.first)
    &&& forall |p: int| #[trigger] life.live(p) && life.frozen != Some(p) ==> life.state(p) is Published
    &&& lease == e.fixed@.owner.1@
    &&& lease.binds(e.fixed@.pointer)
    &&& lease.chunk_value().terminal_empty()
    &&& lease.chunk_value().slot_values().len() <= usize::MAX
    &&& seen.contains(lease.initialized_at())
    &&& link_target(state, g, point, stamp, seen)
    &&& out.2@ == next_generation(state, g)
    &&& S::suffix(lease.chunk_value().slot_values(), out.1, 0, seen)
    &&& S::items(out.1).dom() == life.records.dom()
    &&& forall |p: int| #[trigger] life.records.contains_key(p) ==>
        S::items(out.1)[p] == S::item(life.records[p].0)
}

/// Later generations still have their reader fraction parked at creation.
/// Only the current generation takes a fraction from the consumer.
pub(in crate::queues) open spec fn share_ready<T, S: SlotStorage<T>>(
    state: LiveState<T, S>, g: nat, share: Option<Frac<LiveLease<T, S>>>,
) -> bool {
    let f = entry(state, g).fixed@;
    if state.consumer_auth@.gen_stamp == g {
        share matches Some(r) && r.id() == f.share_id && r.resource() == f.owner
            && r.frac() == remaining(f.key.cells.len())
    } else {
        share.is_none()
    }
}

#[verifier::spinoff_prover]
proof fn take_share<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, tracked e: &mut GenEntry<T, S>,
    tracked current: Option<Frac<LiveLease<T, S>>>, tracked seen: ViewSeen,
) -> (tracked pair: (Frac<LiveLease<T, S>>, LiveSlots<T, S>))
    requires
        final_access(key, state, seen@), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g, *old(e) == entry(state, g),
        share_ready(state, g, current),
    ensures
        pair.0.id() == old(e).fixed@.share_id, pair.0.resource() == old(e).fixed@.owner,
        pair.0.frac() == remaining(old(e).fixed@.key.cells.len()),
        pair.1 == Life::from_parts(old(e).life.unwrap()),
        pair.1.hold() is Free, seen@.contains(pair.1.floor),
        state.consumer_auth@.gen_stamp < g ==> pair.1.consumed == old(e).fixed@.key.first,
        *final(e) == (GenEntry { life: None, consumer_start: None, ..*old(e) }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    assert(gen_entry_valid(key, state, g));
    let tracked life = Life::unpack(e.life.tracked_take(), e.instance.clone());
    assert(life.with_link_word(e.link_point@).valid());
    if state.consumer_auth@.gen_stamp == g {
        (current.tracked_unwrap(), life)
    } else {
        let f = e.fixed@;
        installation_visible(key, state, g, seen@);
        let tracked start = e.consumer_start.tracked_take();
        ThreadView::contains_trans(seen@, state.tail.hist().thread_view(f.born_tail_stamp), start.thread_view());
        let tracked (reader, parked, _) = start.into_inner(seen);
        life.reader.agree(&parked);
        assert(life.floor == f.key.initial);
        ThreadView::contains_trans(seen@, state.tail.hist().thread_view(f.born_tail_stamp), f.key.initial);
        assert(life.consumed == f.key.first);
        (reader, life)
    }
}

/// Project the allocation and all non-marker slot facts without opening
/// the whole queue invariant during permission recovery.
#[verifier::spinoff_prover]
proof fn allocation_ready<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView,
)
    requires
        final_access(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
    ensures ({
        let e = entry(state, g);
        let f = e.fixed@;
        let life = Life::from_parts(e.life.unwrap());
        let lease = f.owner.1@;
        &&& e.life.is_some()
        &&& f.owner.0 == Some(lease) && lease.binds(f.pointer)
        &&& lease.chunk_value().terminal_empty()
        &&& lease.chunk_value().slot_values().len() == f.key.cells.len()
        &&& 0 < f.key.cells.len() <= usize::MAX
        &&& S::accepts(f.key, lease.chunk_value().slot_values())
        &&& seen.contains(lease.initialized_at())
        &&& life.key == guarded_key(f.key, f.owner, f.share_id)
        &&& life.valid_with_link(e.link_point@)
        &&& (e.link_handoff.is_some() <==> g < tip(state))
        &&& (e.link_point@.is_some() <==> g < tip(state))
        &&& (e.link_handoff.is_none() ==> life.frozen.is_none())
    }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    installation_visible(key, state, g, seen);
    let e = entry(state, g);
    let life = Life::from_parts(e.life.unwrap());
    assert(gen_entry_valid(key, state, g));
    let f = e.fixed@;
    let ghost full = life.with_link_word(e.link_point@);
    assert(g <= tip(state));
    if g == tip(state) {
        assert(e.link_point@.is_none());
        assert(life.frozen.is_none());
    } else {
        assert(e.link_handoff.is_some());
        assert(e.link_point@.is_some());
        assert(life.valid_except_link(e.link_point@.unwrap()));
    }
    assert(full.valid());
    assert(full.key.sound());
    assert(0 < f.key.cells.len() <= usize::MAX);
    if g != key.first_gen {
        ThreadView::contains_trans(
            seen, state.tail.hist().thread_view(f.born_tail_stamp), f.owner.1@.initialized_at(),
        );
    }
}

/// Reuniting the reader with its own generation rules out an outstanding
/// loan. Each data position now carries the publication for its ticket.
#[verifier::spinoff_prover]
proof fn ready_to_scan<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView,
)
    requires
        published_interval(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        ({
            let life = Life::from_parts(entry(state, g).life.unwrap());
            &&& life.hold() is Free && seen.contains(life.floor)
        }),
    ensures ({
        let e = entry(state, g);
        let life = Life::from_parts(e.life.unwrap());
        &&& settled(life.with_link_word(e.link_point@), seen)
        &&& forall |p: int| #[trigger] life.live(p) && life.frozen != Some(p) ==> life.state(p) is Published
    }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    assert(gen_entry_valid(key, state, g));
    let e = entry(state, g);
    let life = Life::from_parts(e.life.unwrap());
    let full = life.with_link_word(e.link_point@);
    assert(full.valid());
    assert(full.loaned_word.is_none());
    assert forall |p: int| #[trigger] full.live(p) implies {
        if full.frozen == Some(p) {
            full.state(p) is Freezing
        } else {
            &&& full.state(p) is Published
            &&& full.message(p) matches Some(m) && seen.contains(m.message)
        }
    } by {
        assert(life.live(p));
        if life.frozen == Some(p) {
            assert(life.state(p) is Freezing);
        } else {
            ticket_visible(key, state, g, seen, p);
        }
    };
    assert forall |p: int| #[trigger] life.live(p) && life.frozen != Some(p)
        implies life.state(p) is Published by {
        assert(full.live(p));
    };
}

/// A bounded queue keeps the allocation in the core. Reunite just the
/// slot permissions, including the previous turn of any reused slot.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn withdraw_ring<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, tracked state: LiveState<T, S>,
    tracked cursor: ConsumerCursor<T, S>, tracked seen: ViewSeen,
) -> (tracked packet: S::Terminal)
    requires
        key.words.bounded(), key.consumer_cursor_ready(cursor, seen@),
        cursor.head_tok@.gen_stamp == key.first_gen,
        published_interval(key, state, seen@),
    ensures
        S::suffix(key.first_slots, packet, 0, seen@),
        key.bounded_lease matches Some(owner) && owner.chunk_value().slot_values() == key.first_slots,
        forall |p: int| #[trigger] S::items(packet).contains_key(p) <==>
            cursor.head_tok@.gen_consumed <= p && 2 * (p + 1) <= state.tails@.positions()[state.tails@.tip()],
        forall |p: int| #[trigger] S::items(packet).contains_key(p) ==> {
            &&& state.pub_table@.contains_key(p)
            &&& state.pub_table@[p].0 == key.first_gen
            &&& state.pub_table@[p].2 == S::items(packet)[p]
        },
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(pub_valid);
    let g = key.first_gen;
    let last = state.tails@.tip();
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    assert(state.ledger@.generation_at(last) == g);
    assert(state.generations.contains_key(g));
    assert(state.staged_next.is_none());
    assert(entry(state, g).fixed@ == cursor.gen_receipt.1@.1);
    assert(gen_entry_valid(key, state, g));
    let ghost original = state;
    let tracked mut generations = state.generations;
    let tracked e = GenEntry::unpack(generations.tracked_remove(g));
    let f = e.fixed@;
    assert(e.link_point@.is_none());
    assert(key.first_slots == f.owner.1@.chunk_value().slot_values());
    let tracked life = Life::unpack(e.life.tracked_unwrap(), e.instance);
    assert(life.valid());
    assert(life.frozen.is_none());
    assert(2 * life.end == original.tails@.positions()[last]);
    life.reader.agree(&cursor.reader);
    assert(life.hold() is Free && seen@.contains(life.floor));
    ready_to_scan(key, original, g, seen@);
    assert(settled(life, seen@));
    let tracked share = cursor.share.tracked_unwrap();
    assert(share.frac() == remaining(key.first_slots.len()));
    let ghost active = life;
    let tracked (_, packet) = S::finish_slots(key.first_slots, f.key, life, None, share, seen);
    assert forall |p: int| #[trigger] S::items(packet).contains_key(p) <==>
        cursor.head_tok@.gen_consumed <= p && 2 * (p + 1) <= original.tails@.positions()[last] by {
        if active.live(p) {
            assert(active.state(p) is Published);
            assert(active.records.contains_key(p));
        }
        if active.records.contains_key(p) {
            assert(active.live(p));
        }
    };
    assert forall |p: int| #[trigger] S::items(packet).contains_key(p) implies {
        &&& original.pub_table@.contains_key(p)
        &&& original.pub_table@[p].0 == g
        &&& original.pub_table@[p].2 == S::items(packet)[p]
    } by {
        assert(active.live(p));
        publication_owner(key, original, g, seen@, p);
        assert(active.records.contains_key(p));
    };
    packet
}

/// A committed LINK names the next generation in order, including gaps
/// in the generation numbers. The active allocation still holds null.
#[verifier::spinoff_prover]
proof fn successor_visible<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView,
)
    requires
        final_access(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
    ensures ({
        let e = entry(state, g);
        match e.link_handoff {
            Some(h) => {
                let handoff = FrozenLinkHandoff::from_parts(h);
                &&& e.link_word.is_some()
                &&& link_target(state, g, handoff.successor, Ghost(handoff.succ_stamp), seen)
            },
            None => e.successor matches Some(next)
                && link_target(state, g, next, Ghost(e.fixed@.successor_empty), seen),
        }
    }),
{
    installation_visible(key, state, g, seen);
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    assert(gen_entry_valid(key, state, g));
    let e = entry(state, g);
    let f = e.fixed@;
    if let Some(h) = e.link_handoff {
        let handoff = FrozenLinkHandoff::from_parts(h);
        let message = handoff.publication@.receipt().message_view;
        ThreadView::contains_trans(seen, message, handoff.succ_stored_at);
        assert(state.staged_next.is_none());
        assert(state.generations.contains_key(handoff.next_gen));
        assert(gen_entry_valid(key, state, handoff.next_gen));
        assert forall |j: nat| #[trigger] state.generations.contains_key(j) && g < j implies
            handoff.next_gen <= j by {};
        handoff.successor.get_timestamp_monotonic(seen, handoff.succ_stored_at);
        assert(handoff.successor.hist().value(handoff.succ_stamp) == entry(state, handoff.next_gen).fixed@.pointer);
    } else {
        assert(g == tip(state));
        assert(e.successor.is_some());
        let next = e.successor.unwrap();
        if g == key.first_gen {
            next.get_timestamp_monotonic(seen, key.base);
        } else {
            next.get_timestamp_monotonic(seen, state.tail.hist().thread_view(f.born_tail_stamp));
        }
    }
}

/// Project the publication's final word and the still-vacant marker cell.
#[verifier::spinoff_prover]
proof fn marker_visible<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, seen: ThreadView,
)
    requires
        final_access(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        entry(state, g).link_handoff.is_some(),
    ensures ({
        let e = entry(state, g);
        let f = e.fixed@;
        let life = Life::from_parts(e.life.unwrap());
        let handoff = FrozenLinkHandoff::from_parts(e.link_handoff.unwrap());
        let word = e.link_word.unwrap();
        let receipt = handoff.publication@.receipt();
        let value = handoff.publication@.marker();
        let slots = f.owner.1@.chunk_value().slot_values();
        let i = f.key.index(life.frozen.unwrap());
        &&& life.frozen.is_some()
        &&& i < slots.len()
        &&& S::is_link(value)
        &&& S::link_cell_vacant(slots, i, handoff.cell.value())
        &&& seen.contains(handoff.cell.thread_view())
        &&& lends(f.owner, f.share_id, i, handoff.link_share, seen)
        &&& word.hist().is_max_timestamp(receipt.timestamp)
        &&& word.hist().get_value(receipt.timestamp) == Some(value)
        &&& word.hist().thread_view(receipt.timestamp) == receipt.message_view
        &&& seen.contains(receipt.message_view)
        &&& word.loc() == f.key.cells[i as int]
    }),
{
    installation_visible(key, state, g, seen);
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    assert(gen_entry_valid(key, state, g));
    allocation_ready(key, state, g, seen);
    let e = entry(state, g);
    let h = FrozenLinkHandoff::from_parts(e.link_handoff.unwrap());
    let word = e.link_word.unwrap();
    let message = h.publication@.receipt().message_view;
    h.publication@.expose_record(word);
    ThreadView::contains_trans(seen, message, h.cell.thread_view());
    ThreadView::contains_trans(seen, message, h.link_share.0.thread_view());
    let p = Life::from_parts(e.life.unwrap()).frozen.unwrap();
    e.fixed@.key.index_is_mod(p);
}

/// Recover the stored pointer and the marker's vacant permission together.
#[verifier::spinoff_prover]
proof fn take_successor<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat,
    tracked e: GenEntry<T, S>, seen: ThreadView,
) -> (tracked out: (
    Option<FinalLink<S::Vacancy, Marker<S>, LiveLease<T, S>>>,
    AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>,
))
    requires
        final_access(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        e == (GenEntry { life: None, consumer_start: None, ..entry(state, g) }),
        settled(Life::from_parts(entry(state, g).life.unwrap()).with_link_word(e.link_point@), seen),
    ensures
        quiescent(S::marker(), Life::from_parts(entry(state, g).life.unwrap()), out.0, seen),
        link_target(state, g, out.1, out.2, seen),
{
    successor_visible(key, state, g, seen);
    allocation_ready(key, state, g, seen);
    let f = e.fixed@;
    let slots = f.owner.1@.chunk_value().slot_values();
    let life = Life::from_parts(entry(state, g).life.unwrap());
    let full = life.with_link_word(e.link_point@);
    let tracked link;
    let tracked next;
    let ghost stamp;
    if e.link_handoff.is_some() {
        let tracked h = e.link_handoff.tracked_unwrap();
        marker_visible(key, state, g, seen);
        let tracked handoff = FrozenLinkHandoff::unpack(h);
        let tracked word = e.link_word.tracked_unwrap();
        let receipt = handoff.publication@.receipt();
        let value = handoff.publication@.marker();
        let message = receipt.message_view;
        assert(life.valid_except_link(e.link_point@.unwrap()));
        let p = full.frozen.unwrap();
        let i = f.key.index(p);
        let tracked vacancy = S::link_vacancy_for_scan(slots, f.key, i, value, handoff.cell, seen);
        assert(lends(f.owner, f.share_id, i, handoff.link_share, seen));
        assert((life.key.vacant)(i, (vacancy, handoff.link_share), seen));
        link = Some((
            Ghost(e.link_point@.unwrap()), word, (vacancy, handoff.link_share), Ghost(receipt.timestamp),
        ));
        assert(word.hist().get_value(receipt.timestamp) == Some(value));
        assert(word.hist().thread_view(receipt.timestamp) == message);
        assert(word.loc() == life.key.cells[i as int]);
        assert(life.key.index(p) == i);
        assert(crate::queues::verus::growing_physical::cleanup::current(
            S::marker(), life, seen, i, word, receipt.timestamp,
        ));
        assert(quiescent(S::marker(), life, link, seen));
        stamp = handoff.succ_stamp;
        next = handoff.successor;
    } else {
        assert(g == tip(state));
        assert(e.link_point@.is_none());
        assert(life.frozen.is_none());
        link = None;
        stamp = f.successor_empty;
        next = e.successor.tracked_unwrap();
        assert(quiescent(S::marker(), life, link, seen));
    }
    assert(quiescent(S::marker(), life, link, seen));
    (link, next, Ghost(stamp))
}

/// Withdraw one entry. A frozen predecessor supplies its marker and its
/// successor through the same handoff. The active generation owns a null
/// successor. Both cases use the data-slot records from the live protocol.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn finish_generation<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat,
    tracked parts: GenEntryParts<T, S>, tracked current: Option<Frac<LiveLease<T, S>>>,
    tracked seen: ViewSeen,
) -> (tracked out: Recovered<T, S>)
    requires
        final_access(key, state, seen@), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g, parts == state.generations[g],
        share_ready(state, g, current),
    ensures
        complete_entry(state, g, out, seen@),
        out.2@ == next_generation(state, g),
        match out.2@ {
            None => g == tip(state),
            Some(n) => {
                &&& g < n <= tip(state) && state.generations.contains_key(n)
                &&& forall |j: nat| #[trigger] state.generations.contains_key(j) && g < j ==> n <= j
            },
        },
{
    reveal(complete_entry);
    allocation_ready(key, state, g, seen@);
    let tracked mut e = GenEntry::unpack(parts);
    let tracked (reader, life) = take_share(key, state, g, &mut e, current, seen);
    let f = e.fixed@;
    let slots = f.owner.1@.chunk_value().slot_values();
    ready_to_scan(key, state, g, seen@);
    let tracked (link, next, stamp) = take_successor(key, state, g, e, seen@);
    let tracked (owner, packet) = S::finish_slots(slots, f.key, life, link, reader, seen);
    ((owner.0.tracked_unwrap(), next, stamp), packet, Ghost(next_generation(state, g)))
}

} // verus!
