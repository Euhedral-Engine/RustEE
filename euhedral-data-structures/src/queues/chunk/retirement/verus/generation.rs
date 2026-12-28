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
use crate::queues::sp_access::verus::multi_producer::live::{
    FrozenLinkHandoff, GenEntry, GenEntryParts, Key, LiveKey, LiveLease, LiveSlots, LiveState,
    gen_entry_valid, gen_entry_valid_fields, gen_intervals_valid, live_inv,
};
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

/// A final owner has acquired all publications and returned any borrowed
/// front. The successor of a frozen chunk has already been installed.
pub(in crate::queues) open spec fn final_access<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, seen: ThreadView,
) -> bool {
    &&& live_inv(key, state)
    &&& !key.words.bounded()
    &&& state.tail.hist().value(state.tails@.tip()) & RESIZING == 0
    &&& seen.contains(key.base)
    &&& forall |g: nat| #[trigger] state.generations.contains_key(g)
        && state.consumer_auth@.gen_stamp <= g ==> {
        let e = entry(state, g);
        let life = Life::from_parts(e.life.unwrap());
        let f = e.fixed@;
        &&& (g == key.first_gen ==> seen.contains(f.owner.1@.initialized_at()))
        &&& seen.contains(state.tail.hist().thread_view(f.born_tail_stamp))
        &&& seen.contains(life.floor) && life.loaned_word.is_none()
        &&& (e.link_handoff matches Some(h) ==>
            seen.contains(FrozenLinkHandoff::from_parts(h).publication@.receipt().message_view))
        &&& forall |p: int| #[trigger] life.live(p) && life.frozen != Some(p) ==> {
            &&& life.state(p) is Published
            &&& life.message(p) matches Some(m) && seen.contains(m.message)
        }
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
        let tracked start = e.consumer_start.tracked_take();
        ThreadView::contains_trans(seen@, state.tail.hist().thread_view(f.born_tail_stamp), start.thread_view());
        let tracked (reader, parked, _) = start.into_inner(seen);
        life.reader.agree(&parked);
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
        &&& settled(life.with_link_word(e.link_point@), seen)
    }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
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
    assert(seen.contains(life.floor));
    assert(settled(full, seen)) by {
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
                assert(life.state(p) is Published);
                assert(life.message(p) matches Some(m) && seen.contains(m.message));
            }
        };
    };
    if g != key.first_gen {
        ThreadView::contains_trans(
            seen, state.tail.hist().thread_view(f.born_tail_stamp), f.owner.1@.initialized_at(),
        );
    }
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
    if let Some(h) = e.link_handoff {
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
    let tracked (link, next, stamp) = take_successor(key, state, g, e, seen@);
    let tracked (owner, packet) = S::finish_slots(slots, f.key, life, link, reader, seen);
    ((owner.0.tracked_unwrap(), next, stamp), packet, Ghost(next_generation(state, g)))
}

} // verus!
