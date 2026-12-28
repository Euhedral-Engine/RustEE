// verus: proven
//! Growing single-producer / single-consumer slot ledger and unified SPSC invariant.

pub(in crate::queues) mod cleanup;
pub(in crate::queues) mod consumer;
pub(in crate::queues) mod handoff;

pub(in crate::queues) use handoff::{
    HandoffMeta, HandoffTableInvariant, HandoffTableKey, HandoffTablePred, HandoffTableState,
    new_handoff_table,
};

use super::bounded_physical::live::{LiveInterval, LiveParts, PhysicalWriter, WriterProgress};
use super::bounded_physical::publications::ActivePublications;
use super::bounded_physical::{
    ClaimedHistory, FrontClaim, PhysicalKey, PhysicalReader, ReaderProgress,
};
use super::bounded_reuse_view::{SlotRetirement, covers_head_message, head_carries};
use super::front_history::{FrontMessage, front_history};
use super::growing_physical::life::{Hold, Life, LifeKey, LinkRight, Reader, SlotRight, seen_at};
use super::growing_physical::parts::LifeParts;
use super::growing_physical::tickets::{TicketInstance, empty_tickets};
use super::publication_registry::{
    EnqueuedPublication, Publication, PublicationInstance, empty_registry, record_publication,
    registry_empties, registry_matches, stored_matches, stored_matches_item,
};
use super::sp_credit::sees_latest;
use crate::queues::sp_access::verus::{
    HeadFloor, HeadParts, HeadRight, ProducerParts, ProducerTickets,
};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_release,
};
use euhedral_weak_memory::thread_view::{Objective, ThreadView, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub ghost struct GrowingWriterMeta<R, E, V> {
    pub generation: nat,
    pub life_key: LifeKey<Option<R>, E, V>,
    pub instance: TicketInstance,
    pub entry_bound: Loc,
    pub share_id: Loc,
    pub marker_claim: Loc,
    pub entered: bool,
    pub growing: bool,
    pub in_flight: Option<int>,
    pub prev_link_view: Option<ThreadView>,
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub ghost struct GrowingReaderMeta<R, E, V> {
    pub generation: nat,
    pub life_key: LifeKey<Option<R>, E, V>,
    pub instance: TicketInstance,
    pub entry_bound: Loc,
    pub share_id: Loc,
    pub marker_claim: Loc,
    pub last_head: HeadFloor,
    pub pending_handoff: Option<(nat, HandoffMeta<R, E, V>)>,
    pub taken_vacancy: Option<E>,
}

pub(in crate::queues) type GrowingWriterToken<R, E, V> = GhostVar<GrowingWriterMeta<R, E, V>>;
pub(in crate::queues) type GrowingReaderToken<R, E, V> = GhostVar<GrowingReaderMeta<R, E, V>>;

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(V)]
pub ghost struct GrowingSpscKey<R, V> {
    pub head: CellId,
    pub tail: CellId,
    pub epoch: CellId,
    pub slots: usize,
    pub vacancy: V,
    pub payload: spec_fn(V) -> bool,
    pub link: V,
    pub claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    pub same_item: spec_fn(R, R) -> bool,
    pub reader: Loc,
    pub writer: Loc,
    pub writer_meta: Loc,
    pub reader_meta: Loc,
    pub park_token: Loc,
    pub consumer_park: Loc,
    pub handoff_meta: Loc,
    pub first_marker: (CellId, nat),
    pub registry: Option<InstanceId>,
}

impl<R, V> GrowingSpscKey<R, V> {
    pub(in crate::queues) open spec fn window_size(self) -> int {
        2 * (self.slots as int - 1)
    }

    pub(in crate::queues) open spec fn index(self, ticket: int) -> usize {
        (ticket % self.slots as int) as usize
    }
}

pub(in crate::queues) type GrowingLifeEntry<R, E, V> = (
    LifeParts<Option<R>, E, V>,
    (Ghost<(TicketInstance, Loc, Loc)>, GhostVar<Reader<Option<R>, E>>),
);

pub(in crate::queues) type GrowingSpscTuple<R, E, V> = (
    (HeadParts, (Option<ProducerParts>, Option<AtomicPointsTo<i64>>)),
    (
        (Map<nat, GrowingLifeEntry<R, E, V>>, Map<nat, GhostVarAuth<Option<HeadFloor>>>),
        (
            Map<nat, Map<usize, Ghost<SlotRetirement>>>,
            (
                (GhostVarAuth<ReaderProgress>, GhostVarAuth<WriterProgress>),
                (
                    (GhostVarAuth<GrowingWriterMeta<R, E, V>>, GhostVarAuth<GrowingReaderMeta<R, E, V>>),
                    (
                        (GhostVar<Map<nat, HandoffMeta<R, E, V>>>, GhostVar<Option<(ThreadView, Option<(int, FrontClaim)>)>>),
                        (ActivePublications<R, V>, Ghost<(nat, Option<int>, Option<(nat, HandoffMeta<R, E, V>)>)>),
                    ),
                ),
            ),
        ),
    ),
);

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues) tracked struct GrowingSpscParts<R, E, V> {
    pub head: HeadRight,
    pub tickets: Option<ProducerTickets>,
    pub grow_tail: Option<AtomicPointsTo<i64>>,
    pub lives: Map<nat, GrowingLifeEntry<R, E, V>>,
    pub entry_bounds: Map<nat, GhostVarAuth<Option<HeadFloor>>>,
    pub retired: Map<nat, Map<usize, Ghost<SlotRetirement>>>,
    pub reader: GhostVarAuth<ReaderProgress>,
    pub writer: GhostVarAuth<WriterProgress>,
    pub writer_meta: GhostVarAuth<GrowingWriterMeta<R, E, V>>,
    pub reader_meta: GhostVarAuth<GrowingReaderMeta<R, E, V>>,
    pub handoff_meta: GhostVar<Map<nat, HandoffMeta<R, E, V>>>,
    pub consumer_park_token: GhostVar<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    pub journal: ActivePublications<R, V>,
    pub ghost released: nat,
    pub ghost front_republished: Option<int>,
    pub ghost pending_handoff: Option<(nat, HandoffMeta<R, E, V>)>,
}

pub(in crate::queues) open spec fn option_tickets_from_parts(
    parts: Option<ProducerParts>,
) -> Option<ProducerTickets> {
    match parts {
        Some(p) => Some(ProducerTickets::from_parts(p)),
        None => None,
    }
}

impl<R, E, V> GrowingSpscParts<R, E, V> {
    pub(in crate::queues) closed spec fn from_parts(tuple: GrowingSpscTuple<R, E, V>) -> Self {
        let (
            (head, (tickets, grow_tail)),
            (
                (lives, entry_bounds),
                (
                    retired,
                    (
                        (reader, writer),
                        (
                            (writer_meta, reader_meta),
                            (
                                (handoff_meta, consumer_park_token),
                                (journal, meta_ghost),
                            ),
                        ),
                    ),
                ),
            ),
        ) = tuple;
        Self {
            head: HeadRight::from_parts(head),
            tickets: option_tickets_from_parts(tickets),
            grow_tail,
            lives,
            entry_bounds,
            retired,
            reader,
            writer,
            writer_meta,
            reader_meta,
            handoff_meta,
            consumer_park_token,
            journal,
            released: meta_ghost@.0,
            front_republished: meta_ghost@.1,
            pending_handoff: meta_ghost@.2,
        }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked tuple: GrowingSpscTuple<R, E, V>)
        requires self.tickets matches Some(t) ==> t.owns_tail(),
        ensures Self::from_parts(tuple) == self,
    {
        let tracked head = self.head.pack();
        let tracked tickets = if self.tickets.is_some() {
            Some(self.tickets.tracked_unwrap().pack())
        } else {
            None
        };
        (
            (head, (tickets, self.grow_tail)),
            (
                (self.lives, self.entry_bounds),
                (
                    self.retired,
                    (
                        (self.reader, self.writer),
                        (
                            (self.writer_meta, self.reader_meta),
                            (
                                (self.handoff_meta, self.consumer_park_token),
                                (self.journal, Ghost((self.released, self.front_republished, self.pending_handoff))),
                            ),
                        ),
                    ),
                ),
            ),
        )
    }

    pub(in crate::queues) proof fn unpack(tracked tuple: GrowingSpscTuple<R, E, V>) -> (tracked parts: Self)
        ensures parts == Self::from_parts(tuple),
    {
        let tracked (
            (head, (tickets, grow_tail)),
            (
                (lives, entry_bounds),
                (
                    retired,
                    (
                        (reader, writer),
                        (
                            (writer_meta, reader_meta),
                            (
                                (handoff_meta, consumer_park_token),
                                (journal, meta_ghost),
                            ),
                        ),
                    ),
                ),
            ),
        ) = tuple;
        let tracked head = HeadRight::unpack(head);
        let tracked tickets = if tickets.is_some() {
            Some(ProducerTickets::unpack(tickets.tracked_unwrap()))
        } else {
            None
        };
        Self {
            head, tickets, grow_tail, lives, entry_bounds, retired,
            reader, writer, writer_meta, reader_meta, handoff_meta, consumer_park_token,
            journal,
            released: meta_ghost@.0,
            front_republished: meta_ghost@.1,
            pending_handoff: meta_ghost@.2,
        }
    }

    pub(in crate::queues) proof fn packed_fields(tuple: GrowingSpscTuple<R, E, V>)
        ensures
            Self::from_parts(tuple).head == HeadRight::from_parts(tuple.0.0),
            Self::from_parts(tuple).tickets == option_tickets_from_parts(tuple.0.1.0),
            Self::from_parts(tuple).grow_tail == tuple.0.1.1,
            Self::from_parts(tuple).writer == tuple.1.1.1.0.1,
            Self::from_parts(tuple).writer_meta == tuple.1.1.1.1.0.0,
            Self::from_parts(tuple).reader == tuple.1.1.1.0.0,
            Self::from_parts(tuple).reader_meta == tuple.1.1.1.1.0.1,
            Self::from_parts(tuple).journal == tuple.1.1.1.1.1.1.0,
    {}
}

pub(in crate::queues) open spec fn life_of<R, E, V>(
    parts: GrowingSpscParts<R, E, V>, generation: nat,
) -> Life<Option<R>, E, V> {
    Life::from_parts(parts.lives[generation].0)
}

pub(in crate::queues) open spec fn handoff_meta_matches<R, E, V>(
    key: GrowingSpscKey<R, V>,
    parts: GrowingSpscParts<R, E, V>,
    g: nat,
    meta: HandoffMeta<R, E, V>,
) -> bool {
    let lf = life_of(parts, g);
    let next_lf = life_of(parts, (g + 1) as nat);
    let ids = parts.lives[g].1.0@;
    let next_ids = parts.lives[(g + 1) as nat].1.0@;
    &&& lf.frozen == Some(meta.position)
    &&& meta.position == next_lf.key.first
    &&& lf.state(meta.position) is Linked
    &&& meta.link_stamp == lf.stamp(meta.position)
    &&& meta.link_word == key.link
    &&& lf.link_view == Some(meta.link_view)
    &&& meta.link_view.contains(next_lf.key.initial)
    &&& meta.link_cell == lf.key.cells[lf.key.index(meta.position) as int]
    &&& meta.old_share_id == ids.1
    &&& meta.old_marker_claim == ids.2
    &&& meta.next_first == next_lf.key.first
    &&& meta.next_initial == next_lf.key.initial
    &&& meta.next_cells == next_lf.key.cells
    &&& meta.next_vacant == next_lf.key.vacant
    &&& meta.next_records == next_lf.key.records
    &&& meta.next_link_records == next_lf.key.link_records
    &&& meta.next_entry_bound == parts.entry_bounds[(g + 1) as nat].id()
    &&& meta.next_instance == next_lf.instance
    &&& meta.next_share_id == next_ids.1
    &&& meta.next_marker_claim == next_ids.2
}

pub(in crate::queues) open spec fn growing_life_valid<R, E, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, g: nat,
) -> bool {
    let rgen = parts.reader_meta@.generation;
    let wgen = parts.writer_meta@.generation;
    let lf = life_of(parts, g);
    let w = parts.writer@;
    &&& lf.valid()
    &&& lf.instance == parts.lives[g].1.0@.0
    &&& parts.lives[g].1.1.id() == lf.key.reader
    &&& parts.lives[g].1.1@ == lf.reader@
    &&& lf.key.slots() == key.slots as int
    &&& lf.key.empty == key.vacancy
    &&& lf.key.full == key.payload
    &&& lf.key.link == key.link
    &&& lf.key.first >= 0
    &&& (g == 0 ==> lf.key.first == 0)
    &&& (g < wgen ==> {
        &&& lf.frozen == Some(life_of(parts, (g + 1) as nat).key.first)
        &&& lf.key.first < lf.frozen.unwrap()
        &&& lf.state(lf.frozen.unwrap()) is Linked
        &&& forall |p: int| #[trigger] lf.marks.contains_key(p) && lf.live(p) && p != lf.frozen.unwrap() ==>
            !(lf.state(p) is Claimed)
    })
    &&& (g + 1 < wgen ==>
        parts.handoff_meta@[(g + 1) as nat].link_view.contains(parts.handoff_meta@[g].link_view))
    &&& (g > rgen ==> {
        &&& lf.consumed == lf.key.first
        &&& lf.floor == lf.key.initial
        &&& lf.hold() is Free
        &&& lf.loaned_word.is_none()
        &&& parts.retired[g] == Map::<usize, Ghost<SlotRetirement>>::empty()
    })
    &&& (parts.entry_bounds[g]@ matches Some(ef) ==> {
        &&& covers_head_message(parts.head, ef)
        &&& ef.position == 2 * lf.key.first
        &&& g <= rgen
    })
    &&& (forall |i: usize| #[trigger] parts.retired[g].contains_key(i) ==> {
        &&& i < key.slots
        &&& lf.vacated.contains_key(i)
        &&& parts.retired[g][i]@.ticket == lf.vacated[i].ticket
        &&& parts.retired[g][i]@.seen == lf.vacated[i].seen
        &&& head_carries(parts.head, parts.retired[g][i]@)
    })
    &&& (forall |i: usize| i < key.slots && #[trigger] lf.vacated.contains_key(i) && lf.vacated[i].ticket >= lf.key.first ==>
        parts.retired[g].contains_key(i))
    &&& (forall |i: usize| i < key.slots ==> lf.floor.contains((#[trigger] lf.all_points()[i]).hist().thread_view(lf.empties[i])))
    &&& (forall |t: int| #[trigger] lf.records.contains_key(t) ==> {
        let idx = lf.key.index(t);
        &&& t < w.end
        &&& lf.records[t] matches Some(rec)
        &&& (w.seen.contains(lf.message(t).unwrap().message)
            || lf.floor.contains(lf.message(t).unwrap().message))
        &&& parts.journal.1.contains_key(t)
        &&& key.registry matches Some(reg)
        &&& (g > rgen ==> lf.message(t).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
        &&& if g == rgen && parts.front_republished == Some(t) {
            stored_matches_item(parts.journal.1[t], reg, t, lf.key.cells[idx as int], rec, key.same_item, lf.message(t).unwrap().message)
        } else {
            stored_matches(parts.journal.1[t], reg, Publication {
                ticket: t,
                cell: lf.key.cells[idx as int],
                message: lf.message(t).unwrap(),
                payload: rec,
            })
        }
    })
}

pub(in crate::queues) open spec fn growing_writer_valid<R, E, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>,
) -> bool {
    let wm = parts.writer_meta@;
    let w = parts.writer@;
    let wl = life_of(parts, wm.generation);
    let win = key.window_size();
    &&& wm.life_key == wl.key
    &&& wm.instance == parts.lives[wm.generation].1.0@.0
    &&& wm.share_id == parts.lives[wm.generation].1.0@.1
    &&& wm.marker_claim == parts.lives[wm.generation].1.0@.2
    &&& wm.entry_bound == parts.entry_bounds[wm.generation].id()
    &&& w.park_token == Some(key.park_token)
    &&& w.tickets.valid()
    &&& w.tickets.owns_tail()
    &&& !w.tickets.positions().bounded
    &&& w.tickets.positions().head == key.head
    &&& w.tickets.tail_word().loc() == key.tail
    &&& w.tickets.epoch_word().loc() == key.epoch
    &&& w.tickets.positions().window == win
    &&& w.tickets.positions().first == key.first_marker
    &&& (!wm.growing ==> w.tickets.positions().pending.is_none())
    &&& w.tickets.visible(w.seen)
    &&& w.seen.contains(wl.key.initial)
    &&& (wm.generation == 0 ==> wm.prev_link_view.is_none())
    &&& (wm.generation > 0 ==> (wm.prev_link_view matches Some(lv) && w.seen.contains(lv)))
    &&& (parts.reader_meta@.generation < wm.generation ==>
        wm.prev_link_view == Some(parts.handoff_meta@[(wm.generation - 1) as nat].link_view))
    &&& covers_head_message(parts.head, w.floor)
    &&& w.seen.contains(w.floor.seen)
    &&& parts.tickets.is_some() == !wm.growing
    &&& parts.grow_tail.is_some() == wm.growing
    &&& (parts.tickets matches Some(t) ==> t == w.tickets && t.owns_tail())
    &&& (parts.grow_tail matches Some(gt) ==> gt == w.tickets.tail_word())
    &&& w.end == w.tickets.positions().tail / 2 + parts.released
    &&& 2 * w.end <= w.tickets.positions().epoch
    &&& 2 * wl.key.first <= w.tickets.positions().tail
    &&& w.tickets.positions().tail <= w.tickets.positions().epoch
    &&& (wm.generation == 0 ==> wm.entered)
    &&& (wm.entered ==> w.tickets.positions().epoch == w.floor.position + win
        && 2 * wl.key.first <= w.floor.position)
    &&& (!wm.entered && !wm.growing ==> w.tickets.positions().epoch == 2 * wl.key.first + win
        && w.floor.position <= 2 * wl.key.first)
    &&& (!wm.entered && wm.growing ==> {
        &&& w.floor.position <= 2 * wl.key.first
        &&& (w.tickets.positions().epoch == 2 * wl.key.first + win
            || (wl.frozen.is_none() && wl.end == wl.key.first && w.tickets.positions().epoch == 2 * wl.key.first))
    })
    &&& if !w.reserved {
        &&& !wm.growing && wm.in_flight.is_none()
        &&& wl.frozen.is_none()
        &&& wl.end == w.end
        &&& forall |p: int| #[trigger] wl.marks.contains_key(p) && wl.live(p) ==>
            !(wl.state(p) is Claimed) && !(wl.state(p) is Freezing)
    } else if !wm.growing {
        &&& wm.in_flight == Some(w.end)
        &&& wl.frozen.is_none()
        &&& wl.end == w.end + 1
        &&& 2 * w.end < w.tickets.positions().epoch
        &&& wl.marks.contains_key(w.end) && wl.state(w.end) is Claimed
        &&& forall |p: int| #[trigger] wl.marks.contains_key(p) && wl.live(p) && p != w.end ==>
            !(wl.state(p) is Claimed) && !(wl.state(p) is Freezing)
    } else {
        &&& wm.in_flight.is_none()
        &&& parts.released == 0
        &&& w.tickets.positions().tail == w.tickets.positions().epoch
        &&& w.pending_refresh.is_none()
        &&& if wl.frozen.is_some() {
            &&& wl.frozen == Some(w.end)
            &&& wl.end == w.end + 1
            &&& wl.marks.contains_key(w.end) && wl.state(w.end) is Freezing
            &&& forall |p: int| #[trigger] wl.marks.contains_key(p) && wl.live(p) && p != w.end ==>
                !(wl.state(p) is Claimed) && !(wl.state(p) is Freezing)
        } else {
            &&& !wm.entered
            &&& wl.end == wl.key.first && w.end == wl.key.first
            &&& wl.consumed == wl.key.first
            &&& w.tickets.positions().epoch == 2 * wl.key.first
        }
    }
    &&& (w.pending_refresh matches Some(floor) ==> {
        &&& !w.reserved && !wm.growing && wm.entered && parts.released == 0
        &&& w.tickets.positions().epoch == w.tickets.positions().tail
        &&& w.floor.position < floor.position <= w.tickets.positions().tail
        &&& covers_head_message(parts.head, floor)
    })
}

pub(in crate::queues) open spec fn growing_spsc_valid<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>,
) -> bool {
    let rgen = parts.reader_meta@.generation;
    let wgen = parts.writer_meta@.generation;
    let head_ticket = parts.head.positions()[parts.head.tip()] / 2;
    let rl = life_of(parts, rgen);
    let rp = parts.reader@;
    let min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    &&& 2 <= key.slots <= usize::MAX
    &&& 2 * (key.slots as int - 1) <= i64::MAX
    &&& key.vacancy != key.link && !(key.payload)(key.vacancy) && !(key.payload)(key.link)
    &&& parts.reader.id() == key.reader
    &&& parts.writer.id() == key.writer
    &&& parts.writer_meta.id() == key.writer_meta
    &&& parts.reader_meta.id() == key.reader_meta
    &&& parts.handoff_meta.id() == key.handoff_meta
    &&& parts.consumer_park_token.id() == key.consumer_park
    &&& rgen <= wgen
    &&& parts.head.valid()
    &&& parts.head.word().loc() == key.head
    &&& !rp.parked
    &&& rp.published == head_ticket
    &&& 0 <= rp.published
    &&& sees_latest(parts.head.word(), rp.seen, parts.head.tip())
    &&& rp.seen.contains(rl.floor)
    &&& covers_head_message(parts.head, parts.reader_meta@.last_head)
    &&& parts.reader_meta@.last_head.position == 2 * rp.published
    &&& rp.seen.contains(parts.reader_meta@.last_head.seen)
    &&& rp.loaned() == parts.consumer_park_token@.is_none()
    &&& (rp.loan_floor matches Some((tag, _)) ==> tag == 0 || tag == 1 || tag == 2)
    &&& parts.pending_handoff.is_some() <==> (rp.loan_floor matches Some((tag, _)) && tag == 1)
    &&& rl.loaned_word.is_some() <==> (rp.loan_floor matches Some((tag, _)) && tag == 2)
    &&& parts.reader_meta@.pending_handoff == parts.pending_handoff
    &&& parts.reader_meta@.taken_vacancy == rl.reader@.taken
    &&& (!rp.loaned() ==> {
        &&& parts.consumer_park_token@ matches Some((pv, parked_claim))
        &&& rp.seen.contains(pv)
        &&& !rp.claimed() && !rp.taken && rp.ticket == rp.published
        &&& rp.front_parked == parked_claim.is_some()
        &&& rl.loaned_word.is_none()
        &&& parts.pending_handoff.is_none()
        &&& rl.consumed == rp.published
        &&& match parked_claim {
            None => rl.hold() is Free,
            Some((t, fc)) => {
                &&& t == rp.published
                &&& rl.hold() is Loaned
                &&& rl.consumed < rl.end
                &&& fc.slot == rl.key.cells[rl.key.index(rl.consumed) as int]
                &&& fc.stamp == rl.message(rl.consumed).unwrap().stamp
                &&& fc.history == (key.claim_history)(rl.all_points()[rl.key.index(rl.consumed)])
            }
        }
    })
    &&& (rp.loaned() ==> {
        &&& !rp.front_parked
        &&& rp.claimed() == (rl.hold() is Loaned)
        &&& rp.taken == (rl.hold() is Taken)
        &&& rp.ticket == rl.consumed + (if rl.hold() is Free { 0int } else { 1int })
    })
    &&& (rp.claim matches Some(fc) ==> {
        &&& rl.hold() is Loaned
        &&& rl.consumed < rl.end
        &&& fc.slot == rl.key.cells[rl.key.index(rl.consumed) as int]
        &&& fc.stamp == rl.message(rl.consumed).unwrap().stamp
        &&& fc.history == (key.claim_history)(rl.all_points()[rl.key.index(rl.consumed)])
    })
    &&& rp.republished == parts.front_republished.is_some()
    &&& (parts.front_republished matches Some(t) ==> {
        let idx = rl.key.index(t);
        &&& rl.hold() is Free
        &&& t == rl.consumed
        &&& rl.consumed < rl.end
        &&& t < parts.writer@.end
        &&& !(rl.state(t) is Claimed)
        &&& !(rl.state(t) is Freezing)
        &&& !(rl.state(t) is Linked)
        &&& rl.messages[idx] matches Some(msg)
        &&& seen_at(rl.all_points()[idx], rp.seen, msg.stamp)
    })
    &&& (forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen)
    &&& (forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen)
    &&& (forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen)
    &&& head_ticket <= rl.consumed
    &&& parts.reader_meta@.life_key == rl.key
    &&& parts.reader_meta@.instance == parts.lives[rgen].1.0@.0
    &&& parts.reader_meta@.share_id == parts.lives[rgen].1.0@.1
    &&& parts.reader_meta@.marker_claim == parts.lives[rgen].1.0@.2
    &&& parts.reader_meta@.entry_bound == parts.entry_bounds[rgen].id()
    &&& (parts.pending_handoff matches Some((pg, pm)) ==> {
        &&& pg + 1 == rgen
        &&& parts.handoff_meta@.contains_key(pg)
        &&& parts.handoff_meta@[pg] == pm
        &&& pm.next_first == rl.key.first
        &&& pm.next_initial == rl.key.initial
        &&& pm.next_cells == rl.key.cells
        &&& pm.next_entry_bound == parts.entry_bounds[rgen].id()
        &&& pm.next_instance == rl.instance
        &&& pm.next_share_id == parts.lives[rgen].1.0@.1
        &&& pm.next_marker_claim == parts.lives[rgen].1.0@.2
    })
    &&& (forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen)
    &&& (forall |g: nat| rgen <= g < wgen ==> #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]))
    &&& key.registry matches Some(reg)
        && registry_matches(parts.journal.0, reg, parts.writer@.end)
    &&& (forall |t: int, v: ThreadView| #[trigger] registry_empties(parts.journal.0).contains((t, v)) ==> {
        let wl = life_of(parts, wgen);
        let idx = wl.key.index(t);
        &&& t <= parts.writer@.end
        &&& (t == parts.writer@.end ==> {
            ||| (wl.all_points()[idx].get_timestamp(v) matches Some(s) && s <= wl.empties[idx])
            ||| (parts.writer_meta@.prev_link_view matches Some(lv) && !v.contains(lv))
        })
    })
    &&& (forall |t: int| #[trigger] parts.journal.1.contains_key(t) ==> t < parts.writer@.end)
    &&& (forall |g: nat| rgen <= g <= wgen ==> #[trigger] growing_life_valid(key, parts, g))
    &&& growing_writer_valid(key, parts)
}

pub(in crate::queues) struct GrowingSpscInterval;

impl<R: Objective, E: Objective, V> InvariantPredicate<GrowingSpscKey<R, V>, GrowingSpscTuple<R, E, V>>
    for GrowingSpscInterval
{
    closed spec fn inv(key: GrowingSpscKey<R, V>, tuple: GrowingSpscTuple<R, E, V>) -> bool {
        growing_spsc_valid(key, GrowingSpscParts::from_parts(tuple))
    }
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub ghost enum SpscKey<R, E, V> {
    Bounded(PhysicalKey<R, E, V>),
    Growing(GrowingSpscKey<R, V>),
}

impl<R, E, V> SpscKey<R, E, V> {
    pub(in crate::queues) open spec fn is_bounded(self) -> bool {
        self is Bounded
    }

    pub(in crate::queues) open spec fn head(self) -> CellId {
        match self {
            SpscKey::Bounded(k) => k.window.head,
            SpscKey::Growing(k) => k.head,
        }
    }

    pub(in crate::queues) open spec fn tail(self) -> CellId {
        match self {
            SpscKey::Bounded(k) => k.window.tail,
            SpscKey::Growing(k) => k.tail,
        }
    }

    pub(in crate::queues) open spec fn epoch(self) -> CellId {
        match self {
            SpscKey::Bounded(k) => k.window.epoch,
            SpscKey::Growing(k) => k.epoch,
        }
    }

    pub(in crate::queues) open spec fn writer(self) -> Loc {
        match self {
            SpscKey::Bounded(k) => k.writer,
            SpscKey::Growing(k) => k.writer,
        }
    }

    pub(in crate::queues) open spec fn reader(self) -> Loc {
        match self {
            SpscKey::Bounded(k) => k.reader,
            SpscKey::Growing(k) => k.reader,
        }
    }

    pub(in crate::queues) open spec fn window_size(self) -> int {
        match self {
            SpscKey::Bounded(k) => 2 * k.window.capacity as int,
            SpscKey::Growing(k) => k.window_size(),
        }
    }

    pub(in crate::queues) open spec fn slots(self) -> int {
        match self {
            SpscKey::Bounded(k) => k.window.cells.len() as int,
            SpscKey::Growing(k) => k.slots as int,
        }
    }

    pub(in crate::queues) open spec fn registry(self) -> Option<InstanceId> {
        match self {
            SpscKey::Bounded(k) => k.registry,
            SpscKey::Growing(k) => k.registry,
        }
    }

    pub(in crate::queues) open spec fn vacancy(self) -> V {
        match self {
            SpscKey::Bounded(k) => k.vacancy,
            SpscKey::Growing(k) => k.vacancy,
        }
    }

    pub(in crate::queues) open spec fn payload(self) -> spec_fn(V) -> bool {
        match self {
            SpscKey::Bounded(k) => k.payload,
            SpscKey::Growing(k) => k.payload,
        }
    }
}

pub(in crate::queues) type SpscParts<R, E, V> = (
    Option<LiveParts<R, E, V>>,
    Option<GrowingSpscTuple<R, E, V>>,
);

pub struct SpscInterval;

impl<R: Objective, E: Objective, V> InvariantPredicate<SpscKey<R, E, V>, SpscParts<R, E, V>>
    for SpscInterval
{
    closed spec fn inv(key: SpscKey<R, E, V>, state: SpscParts<R, E, V>) -> bool {
        match (key, state) {
            (SpscKey::Bounded(k), (Some(s), None)) => LiveInterval::inv(k, s),
            (SpscKey::Growing(k), (None, Some(s))) => GrowingSpscInterval::inv(k, s),
            _ => false,
        }
    }
}

pub struct SpscOptInterval;

impl<R: Objective, E: Objective, V> InvariantPredicate<Option<SpscKey<R, E, V>>, SpscParts<R, E, V>>
    for SpscOptInterval
{
    open spec fn inv(key: Option<SpscKey<R, E, V>>, state: SpscParts<R, E, V>) -> bool {
        match key {
            Some(k) => SpscInterval::inv(k, state),
            None => state.0.is_none() && state.1.is_none(),
        }
    }
}

pub(in crate::queues) type SpscOptInv<R, E, V> = euhedral_weak_memory::invariant::ObjectiveInvariant<
    Option<SpscKey<R, E, V>>,
    SpscParts<R, E, V>,
    SpscOptInterval,
>;

/// Ghost selector for zero-branch unified consumer protocol dispatch.
#[allow(dead_code, reason = "proof-only protocol selector erased from native builds")]
pub(in crate::queues) ghost enum ConsumerMode {
    Spsc,
    LiveMp,
    BoundedMp,
}

pub(in crate::queues) proof fn inactive_spsc_inv<R: Objective, E: Objective, V>(ns: int)
    -> (tracked inv: SpscOptInv<R, E, V>)
    ensures
        inv.constant().is_none(),
        inv.namespace() == ns,
{
    euhedral_weak_memory::invariant::ObjectiveInvariant::new(None, (None, None), ns)
}

pub(in crate::queues) proof fn spsc_bounded<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
) -> (tracked state: SpscParts<R, E, V>)
    requires LiveInterval::inv(key, live),
    ensures SpscInterval::inv(SpscKey::Bounded(key), state), state == (Some(live), None),
{
    (Some(live), None)
}

pub(in crate::queues) proof fn spsc_growing<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked parts: GrowingSpscParts<R, E, V>,
) -> (tracked state: SpscParts<R, E, V>)
    requires growing_spsc_valid(key, parts),
    ensures SpscInterval::inv(SpscKey::Growing(key), state),
        state.0.is_none(), state.1.is_some(),
        GrowingSpscParts::from_parts(state.1.unwrap()) == parts,
{
    (None, Some(parts.pack()))
}

pub(in crate::queues) proof fn spsc_into_bounded<R: Objective, E: Objective, V>(
    tracked spsc: SpscParts<R, E, V>, key: SpscKey<R, E, V>,
) -> (tracked live: LiveParts<R, E, V>)
    requires SpscInterval::inv(key, spsc), key is Bounded,
    ensures match key {
        SpscKey::Bounded(k) => LiveInterval::inv(k, live),
        _ => false,
    }, spsc == (Some(live), None),
{
    spsc.0.tracked_unwrap()
}

pub(in crate::queues) proof fn spsc_borrow_bounded<R: Objective, E: Objective, V>(
    tracked spsc: &SpscParts<R, E, V>, key: SpscKey<R, E, V>,
) -> (tracked live: &LiveParts<R, E, V>)
    requires SpscInterval::inv(key, *spsc), key is Bounded,
    ensures match key {
        SpscKey::Bounded(k) => LiveInterval::inv(k, *live),
        _ => false,
    }, *spsc == (Some(*live), None),
{
    spsc.0.tracked_borrow()
}

pub(in crate::queues) proof fn spsc_into_growing<R: Objective, E: Objective, V>(
    tracked spsc: SpscParts<R, E, V>, key: SpscKey<R, E, V>,
) -> (tracked parts: GrowingSpscParts<R, E, V>)
    requires SpscInterval::inv(key, spsc), key is Growing,
    ensures
        spsc.0.is_none(), spsc.1.is_some(),
        parts == GrowingSpscParts::from_parts(spsc.1.unwrap()),
        match key {
            SpscKey::Growing(k) => growing_spsc_valid(k, parts),
            _ => false,
        },
{
    GrowingSpscParts::unpack(spsc.1.tracked_unwrap())
}

pub(in crate::queues) proof fn spsc_borrow_growing<R: Objective, E: Objective, V>(
    tracked spsc: &SpscParts<R, E, V>, key: SpscKey<R, E, V>,
) -> (tracked tuple: &GrowingSpscTuple<R, E, V>)
    requires SpscInterval::inv(key, *spsc), key is Growing,
    ensures match key {
        SpscKey::Growing(k) => growing_spsc_valid(k, GrowingSpscParts::from_parts(*tuple)),
        _ => false,
    }, *spsc == (None, Some(*tuple)),
{
    spsc.1.tracked_borrow()
}

pub(in crate::queues) proof fn growing_parts_valid<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tuple: GrowingSpscTuple<R, E, V>,
)
    requires GrowingSpscInterval::inv(key, tuple),
    ensures growing_spsc_valid(key, GrowingSpscParts::from_parts(tuple)),
{}

/// Strictly orders chunk starts along the live chain: if `rgen < wgen`, `head_ticket <= life(wgen).key.first`.
proof fn chain_first_monotone<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, lo: nat, hi: nat,
)
    requires
        growing_spsc_valid(key, parts),
        parts.reader_meta@.generation <= lo <= hi <= parts.writer_meta@.generation,
    ensures
        life_of(parts, lo).key.first <= life_of(parts, hi).key.first,
        lo < hi ==> life_of(parts, lo).consumed <= life_of(parts, hi).key.first,
    decreases hi - lo,
{
    if lo < hi {
        let prev = (hi - 1) as nat;
        chain_first_monotone(key, parts, lo, prev);
        assert(growing_life_valid(key, parts, prev));
        let prev_life = life_of(parts, prev);
        assert(prev_life.frozen == Some(life_of(parts, hi).key.first));
        assert(prev_life.consumed <= prev_life.frozen.unwrap());
        assert(prev_life.key.first < prev_life.frozen.unwrap());
    }
}

/// A loaned item precedes the idle writer, including across a chain of chunks.
pub(in crate::queues) proof fn claimed_before_writer<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>,
)
    requires
        growing_spsc_valid(key, parts),
        !parts.writer@.reserved,
        parts.reader@.claimed(),
    ensures parts.reader@.ticket <= parts.writer@.end,
{
    let rgen = parts.reader_meta@.generation;
    let wgen = parts.writer_meta@.generation;
    let rl = life_of(parts, rgen);
    let wl = life_of(parts, wgen);
    assert(growing_life_valid(key, parts, rgen));
    assert(growing_life_valid(key, parts, wgen));
    assert(parts.reader@.loaned());
    assert(rl.hold() is Loaned);
    assert(rl.state(rl.consumed) is Loaned);
    if rgen < wgen {
        let next = (rgen + 1) as nat;
        assert(rl.frozen == Some(life_of(parts, next).key.first));
        assert(rl.state(rl.frozen.unwrap()) is Linked);
        assert(rl.consumed < rl.frozen.unwrap());
        chain_first_monotone(key, parts, next, wgen);
        assert(life_of(parts, next).key.first <= wl.key.first);
    }
}

/// Orders `LINK` release views monotonically along the live chain of linked chunks.
pub(in crate::queues) proof fn chain_link_views_monotone<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, lo: nat, hi: nat,
)
    requires
        growing_spsc_valid(key, parts),
        parts.reader_meta@.generation <= lo <= hi < parts.writer_meta@.generation,
    ensures
        parts.handoff_meta@[hi].link_view.contains(parts.handoff_meta@[lo].link_view),
    decreases hi - lo,
{
    if lo < hi {
        let prev = (hi - 1) as nat;
        chain_link_views_monotone(key, parts, lo, prev);
        assert(growing_life_valid(key, parts, prev));
        ThreadView::contains_trans(
            parts.handoff_meta@[hi].link_view,
            parts.handoff_meta@[prev].link_view,
            parts.handoff_meta@[lo].link_view,
        );
    }
}

/// If the consumer's advertised head has passed the current chunk's start, the consumer is in the current chunk.
pub(in crate::queues) proof fn head_past_start_means_same_generation<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>,
)
    requires growing_spsc_valid(key, parts),
    ensures
        ({
            let rgen = parts.reader_meta@.generation;
            let wgen = parts.writer_meta@.generation;
            let head_ticket = parts.head.positions()[parts.head.tip()] / 2;
            let wl = life_of(parts, wgen);
            &&& head_ticket <= parts.writer@.end
            &&& (rgen < wgen ==> head_ticket <= wl.key.first)
            &&& (head_ticket > wl.key.first ==> rgen == wgen && head_ticket <= wl.consumed)
        }),
{
    let rgen = parts.reader_meta@.generation;
    let wgen = parts.writer_meta@.generation;
    let head_ticket = parts.head.positions()[parts.head.tip()] / 2;
    assert(growing_life_valid(key, parts, rgen));
    assert(growing_life_valid(key, parts, wgen));
    chain_first_monotone(key, parts, rgen, wgen);
    let wl = life_of(parts, wgen);
    if rgen < wgen {
        assert(head_ticket <= life_of(parts, rgen).consumed <= wl.key.first);
        assert(wl.key.first <= wl.consumed <= wl.end);
    } else {
        assert(rgen == wgen);
        assert(head_ticket <= wl.consumed);
    }
    if parts.writer@.reserved {
        if !parts.writer_meta@.growing {
            assert(wl.end == parts.writer@.end + 1);
            assert(wl.state(parts.writer@.end) is Claimed);
            assert(!(wl.state(parts.writer@.end) is Retired));
            assert(wl.consumed <= parts.writer@.end);
        } else if wl.frozen.is_some() {
            assert(wl.frozen == Some(parts.writer@.end));
            assert(wl.consumed <= parts.writer@.end);
        } else {
            assert(wl.consumed == parts.writer@.end);
        }
    } else {
        assert(wl.end == parts.writer@.end);
        assert(wl.consumed <= parts.writer@.end);
    }
}

/// Proves that the writer has room in the active chunk life and sees the slot's vacancy view.
proof fn writer_can_claim_current<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: &GrowingSpscParts<R, E, V>,
    tracked wl: &Life<Option<R>, E, V>, seen: ThreadView, for_link: bool,
)
    requires
        growing_spsc_valid(key, *parts),
        !parts.writer@.reserved,
        *wl == life_of(*parts, parts.writer_meta@.generation),
        seen.contains(parts.writer@.seen),
        if for_link {
            2 * parts.writer@.end == parts.writer@.tickets.positions().epoch
        } else {
            2 * parts.writer@.end < parts.writer@.tickets.positions().epoch
        },
    ensures
        wl.end - wl.consumed < wl.key.slots(),
        seen.contains(wl.next_seen()),
{
    let wgen = parts.writer_meta@.generation;
    let wm = parts.writer_meta@;
    let w = parts.writer@;
    let head_ticket = parts.head.positions()[parts.head.tip()] / 2;
    let slots = key.slots as int;
    assert(growing_life_valid(key, *parts, wgen));
    head_past_start_means_same_generation(key, *parts);
    assert(wl.end == w.end);
    assert(wl.key.slots() == slots);
    if !wm.entered || w.floor.position == 2 * wl.key.first {
        assert(w.tickets.positions().epoch == 2 * wl.key.first + 2 * (slots - 1));
        assert(w.end <= wl.key.first + slots - 1);
        assert(wl.key.first <= wl.consumed);
        assert(wl.end - wl.consumed < slots);
        wl.first_round_seen();
        assert(wl.next_seen() == wl.key.initial);
        ThreadView::contains_trans(seen, w.seen, wl.key.initial);
    } else {
        assert(wm.entered);
        assert(w.floor.position > 2 * wl.key.first);
        assert(covers_head_message(parts.head, w.floor));
        assert(parts.head.positions().contains_key(w.floor.stamp));
        assert(parts.head.word().hist().contains_timestamp(w.floor.stamp));
        assert(w.floor.stamp <= parts.head.tip());
        assert(parts.head.positions()[w.floor.stamp] <= parts.head.positions()[parts.head.tip()]);
        assert(parts.head.positions()[parts.head.tip()] % 2 == 0);
        assert(w.floor.position <= 2 * head_ticket);
        assert(head_ticket > wl.key.first);
        assert(parts.reader_meta@.generation == wgen);
        assert(head_ticket <= wl.consumed);
        assert(w.floor.position % 2 == 0);
        assert(w.tickets.positions().epoch == w.floor.position + 2 * (slots - 1));
        assert(w.end <= w.floor.position / 2 + slots - 1);
        assert(wl.end - wl.consumed < slots);
        wl.next_slot_is_vacant();
        let prev = wl.end - slots;
        if prev < wl.key.first {
            wl.first_round_seen();
            ThreadView::contains_trans(seen, w.seen, wl.key.initial);
        } else {
            let idx = wl.key.index(wl.end);
            wl.key.index_is_mod(wl.end);
            assert(idx < key.slots);
            assert(wl.empties.contains_key(idx));
            assert(wl.vacated.contains_key(idx));
            assert(wl.vacated[idx].ticket == prev);
            assert(parts.retired[wgen].contains_key(idx));
            let retirement = parts.retired[wgen][idx]@;
            assert(2 * prev < w.floor.position);
            ThreadView::contains_trans(seen, w.seen, w.floor.seen);
            wl.next_seen_from_head_sample(parts.head, w.floor, retirement, seen);
        }
    }
}

/// Initializes a growing SPSC invariant for generation 0 (with consumer cursor initially checked out
/// until `growing_park_consumer` parks it before sharing).
pub(in crate::queues) proof fn prepare_growing_spsc<R: Objective, E: Objective, V>(
    head_loc: CellId, tail_loc: CellId, epoch_loc: CellId, slots: usize,
    vacancy: V, payload: spec_fn(V) -> bool, link: V,
    claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    same_item: spec_fn(R, R) -> bool,
    cells: Seq<CellId>, initial: ThreadView,
    vacant: spec_fn(usize, E, ThreadView) -> bool,
    records: spec_fn(usize, Option<R>, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    link_records: spec_fn(usize, Option<R>, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    tracked vacancies: Map<usize, E>,
    tracked points: Map<usize, AtomicPointsTo<V>>,
    empties: Map<usize, nat>,
    tracked head: HeadRight,
    tracked tickets: ProducerTickets,
    floor: HeadFloor,
    producer_seen: ThreadView,
    tracked entry_bound: GhostVarAuth<Option<HeadFloor>>,
    park_token: Loc,
    share_id: Loc,
    marker_claim: Loc,
) -> (tracked out: (
    Ghost<GrowingSpscKey<R, V>>,
    GrowingSpscParts<R, E, V>,
    PhysicalReader,
    PhysicalWriter,
    GrowingWriterToken<R, E, V>,
    GrowingReaderToken<R, E, V>,
    PublicationInstance,
    TicketInstance,
    GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    GhostVarAuth<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
))
    requires
        2 <= slots <= usize::MAX,
        2 * (slots as int - 1) <= i64::MAX,
        cells.len() == slots,
        vacancy != link && !payload(vacancy) && !payload(link),
        forall |i: usize, e: E, a: ThreadView, b: ThreadView|
            #![trigger vacant(i, e, a), b.contains(a)]
            vacant(i, e, a) && b.contains(a) ==> vacant(i, e, b),
        head.valid(), head.word().loc() == head_loc,
        head.positions()[head.tip()] == 0,
        sees_latest(head.word(), initial, head.tip()),
        tickets.valid(), tickets.owns_tail(), !tickets.positions().bounded,
        tickets.positions().head == head_loc,
        tickets.tail_word().loc() == tail_loc,
        tickets.epoch_word().loc() == epoch_loc,
        tickets.positions().window == 2 * (slots as int - 1),
        tickets.positions().tail == 0,
        tickets.positions().epoch == 2 * (slots as int - 1),
        tickets.positions().pending.is_none(),
        tickets.visible(producer_seen),
        producer_seen.contains(initial),
        covers_head_message(head, floor),
        floor.position == 0,
        initial.contains(floor.seen),
        producer_seen.contains(floor.seen),
        entry_bound@.is_none(),
        forall |i: usize| #[trigger] vacancies.contains_key(i) <==> i < slots,
        forall |i: usize| #[trigger] vacancies.contains_key(i) ==> vacant(i, vacancies[i], initial),
        forall |i: usize| #[trigger] points.contains_key(i) <==> i < slots,
        forall |i: usize| #[trigger] empties.contains_key(i) <==> i < slots,
        forall |i: usize| #[trigger] points.contains_key(i) ==> {
            &&& points[i].loc() == cells[i as int]
            &&& front_history(points[i], empties[i], vacancy, None)
            &&& seen_at(points[i], initial, empties[i])
            &&& initial.contains(points[i].hist().thread_view(empties[i]))
            &&& points[i].covers_messages(empties[i], initial)
        },
    ensures
        growing_spsc_valid(out.0@, out.1),
        out.0@.head == head_loc, out.0@.tail == tail_loc, out.0@.epoch == epoch_loc,
        out.0@.slots == slots, out.0@.vacancy == vacancy, out.0@.payload == payload,
        out.0@.link == link, out.0@.claim_history == claim_history,
        out.0@.same_item == same_item,
        out.0@.reader == out.2.id(), out.0@.writer == out.3.id(),
        out.0@.writer_meta == out.4.id(), out.0@.reader_meta == out.5.id(),
        out.0@.park_token == park_token,
        out.0@.handoff_meta == out.8.id(),
        out.0@.consumer_park == out.9.id(),
        out.0@.first_marker == tickets.positions().first,
        out.0@.registry == Some(out.6.id()),
        out.1.pending_handoff.is_none(),
        out.2@ == (ReaderProgress {
            ticket: 0, published: 0, claim: None, loan_floor: Some((0, initial)), parked: false,
            seen: initial, taken: false, republished: false, front_parked: false,
        }),
        out.3@ == (WriterProgress {
            tickets, end: 0, reserved: false, seen: producer_seen, floor, pending_refresh: None,
            initial, park_token: Some(park_token),
        }),
        out.4@.generation == 0, out.4@.entered, !out.4@.growing, out.4@.in_flight.is_none(),
        out.4@.prev_link_view.is_none(),
        out.4@.instance == out.7, out.4@.entry_bound == entry_bound.id(),
        out.4@.share_id == share_id, out.4@.marker_claim == marker_claim,
        out.4@.life_key.cells == cells, out.4@.life_key.first == 0,
        out.4@.life_key.initial == initial,
        out.4@.life_key.empty == vacancy, out.4@.life_key.full == payload, out.4@.life_key.link == link,
        out.4@.life_key.vacant == vacant, out.4@.life_key.records == records,
        out.4@.life_key.link_records == link_records,
        out.5@.generation == 0, out.5@.life_key == out.4@.life_key, out.5@.instance == out.7,
        out.5@.entry_bound == entry_bound.id(),
        out.5@.share_id == share_id, out.5@.marker_claim == marker_claim,
        out.5@.last_head == floor,
        out.5@.pending_handoff.is_none(),
        out.5@.taken_vacancy.is_none(),
        out.8@ == Map::<nat, HandoffMeta<R, E, V>>::empty(),
        out.9@.is_none(),
{
    let tracked (ticket_inst, ticket_next) = empty_tickets(0);
    let tracked (life_reader_auth, life_reader_var) = GhostVarAuth::new(Reader::<Option<R>, E> {
        consumed: 0, floor: initial, hold: Hold::Free, taken: None, lent: None,
    });
    let ghost life_key = LifeKey::<Option<R>, E, V> {
        cells, first: 0, initial, registry: ticket_inst.id(), reader: life_reader_auth.id(),
        empty: vacancy, full: payload, link, vacant, records, link_records,
    };
    let tracked life0 = Life::begin(
        life_key, ticket_inst, ticket_next, life_reader_auth, vacancies, points, empties,
    );
    let tracked life0_inst = life0.instance.clone();
    let ghost inst_ghost = life0.instance;
    let tracked life0_parts = life0.pack();
    let tracked (reader_auth, reader_var) = GhostVarAuth::new(ReaderProgress {
        ticket: 0, published: 0, claim: None, loan_floor: Some((0, initial)), parked: false,
        seen: initial, taken: false, republished: false, front_parked: false,
    });
    let tracked (writer_auth, writer_var) = GhostVarAuth::new(WriterProgress {
        tickets, end: 0, reserved: false, seen: producer_seen, floor, pending_refresh: None,
        initial, park_token: Some(park_token),
    });
    let tracked (wmeta_auth, wmeta_var) = GhostVarAuth::new(GrowingWriterMeta {
        generation: 0, life_key, instance: inst_ghost, entry_bound: entry_bound.id(),
        share_id, marker_claim,
        entered: true, growing: false, in_flight: None, prev_link_view: None,
    });
    let tracked (rmeta_auth, rmeta_var) = GhostVarAuth::new(GrowingReaderMeta {
        generation: 0, life_key, instance: inst_ghost, entry_bound: entry_bound.id(),
        share_id, marker_claim, last_head: floor, pending_handoff: None, taken_vacancy: None,
    });
    let tracked (handoff_meta_auth, handoff_meta_var) =
        GhostVarAuth::<Map<nat, HandoffMeta<R, E, V>>>::new(Map::empty());
    let tracked (cons_park_auth, cons_park_var) =
        GhostVarAuth::<Option<(ThreadView, Option<(int, FrontClaim)>)>>::new(None);
    let tracked (pub_inst, pub_reg) = empty_registry();
    let tracked mut lives = Map::tracked_empty();
    lives.tracked_insert(0nat, (life0_parts, (Ghost((inst_ghost, share_id, marker_claim)), life_reader_var)));
    let tracked mut entry_bounds = Map::tracked_empty();
    entry_bounds.tracked_insert(0nat, entry_bound);
    let tracked mut retired = Map::tracked_empty();
    retired.tracked_insert(0nat, Map::tracked_empty());
    let ghost key = GrowingSpscKey {
        head: head_loc, tail: tail_loc, epoch: epoch_loc, slots,
        vacancy, payload, link, claim_history, same_item,
        reader: reader_var.id(), writer: writer_var.id(),
        writer_meta: wmeta_var.id(), reader_meta: rmeta_var.id(),
        park_token,
        consumer_park: cons_park_auth.id(),
        handoff_meta: handoff_meta_auth.id(),
        first_marker: tickets.positions().first,
        registry: Some(pub_inst.id()),
    };
    let tracked parts = GrowingSpscParts {
        head, tickets: Some(tickets), grow_tail: None, lives, entry_bounds, retired,
        reader: reader_auth, writer: writer_auth,
        writer_meta: wmeta_auth, reader_meta: rmeta_auth,
        handoff_meta: handoff_meta_var,
        consumer_park_token: cons_park_var,
        journal: (pub_reg, Map::tracked_empty()),
        released: 0,
        front_republished: None,
        pending_handoff: None,
    };
    assert(life_of(parts, 0) == Life::from_parts(life0_parts));
    assert forall |i: usize| i < key.slots && #[trigger] life_of(parts, 0).vacated.contains_key(i) implies
        life_of(parts, 0).vacated[i].ticket < 0 by {
        assert(life_of(parts, 0).vacant.contains_key(i));
    };
    assert forall |t: int| !#[trigger] life_of(parts, 0).records.contains_key(t) by {
        if life_of(parts, 0).records.contains_key(t) {
            assert(life_of(parts, 0).live(t));
        }
    };
    assert forall |i: usize| i < key.slots implies
        life_of(parts, 0).floor.contains((#[trigger] life_of(parts, 0).all_points()[i]).hist().thread_view(life_of(parts, 0).empties[i])) by {
        assert(points.contains_key(i));
        assert(life_of(parts, 0).all_points()[i] == points[i]);
        assert(life_of(parts, 0).empties[i] == empties[i]);
    };
    assert(growing_life_valid(key, parts, 0));
    assert(growing_writer_valid(key, parts));
    (
        Ghost(key), parts, reader_var, writer_var, wmeta_var, rmeta_var, pub_inst, life0_inst,
        handoff_meta_auth, cons_park_auth,
    )
}

/// Claims the next writable slot in the active growing chunk, lending its vacancy `E` and `SlotRight`.
pub(in crate::queues) proof fn growing_claim_slot<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked writer: &mut PhysicalWriter, tracked wmeta: &mut GrowingWriterToken<R, E, V>,
    seen: ThreadView,
) -> (tracked out: (GrowingSpscParts<R, E, V>, SlotRight, E))
    requires
        growing_spsc_valid(key, parts),
        old(writer).id() == key.writer, old(wmeta).id() == key.writer_meta,
        instance == old(wmeta)@.instance,
        !old(writer)@.reserved,
        seen.contains(old(writer)@.seen),
        2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
    ensures
        growing_spsc_valid(key, out.0),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { in_flight: Some(old(writer)@.end), ..old(wmeta)@ }),
        out.1.position == old(writer)@.end,
        out.1.ticket.instance_id() == old(wmeta)@.life_key.registry,
        seen.contains(out.1.mark@.seen),
        out.1.mark@.granted == seen,
        (old(wmeta)@.life_key.vacant)(old(wmeta)@.life_key.index(old(writer)@.end), out.2, out.1.mark@.seen),
{
    let tracked mut parts = parts;
    let ghost orig_parts = parts;
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    let ghost wgen = wmeta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    let ghost prior_w = writer@;
    let ghost prior_wm = wmeta@;
    assert(growing_life_valid(key, parts, wgen));
    let tracked (wl_parts, wl_meta) = parts.lives.tracked_remove(wgen);
    let ghost before_parts = GrowingSpscParts {
        lives: parts.lives.insert(wgen, (wl_parts, wl_meta)), ..parts
    };
    assert(before_parts.lives =~= orig_parts.lives);
    assert(before_parts == orig_parts);
    let tracked mut wl = Life::unpack(wl_parts, instance);
    let ghost before_wl = wl;
    assert(growing_spsc_valid(key, before_parts));
    writer_can_claim_current(key, &before_parts, &wl, seen, false);
    let tracked (right, vacancy) = wl.claim(seen);
    parts.lives.tracked_insert(wgen, (wl.pack(), wl_meta));
    parts.writer.update(writer, WriterProgress { reserved: true, ..prior_w });
    parts.writer_meta.update(wmeta, GrowingWriterMeta { in_flight: Some(prior_w.end), ..prior_wm });
    assert(life_of(parts, wgen) == wl);
    assert(wl.key == before_wl.key);
    assert(wl.all_points() == before_wl.all_points());
    if wgen == rgen && wl.consumed < before_wl.end {
        assert(wl.state(wl.consumed) == before_wl.state(wl.consumed));
        assert(wl.message(wl.consumed) == before_wl.message(wl.consumed));
    }
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(before_parts, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        if g == wgen {
            assert(life_of(parts, g) == wl);
            assert(wl.vacated == before_wl.vacated);
            assert forall |i: usize| i < key.slots implies
                wl.floor.contains((#[trigger] wl.all_points()[i]).hist().thread_view(wl.empties[i])) by {
                assert(before_wl.floor.contains(before_wl.all_points()[i].hist().thread_view(before_wl.empties[i])));
            };
            assert forall |t: int| #[trigger] wl.records.contains_key(t) implies {
                let ti = wl.key.index(t);
                &&& t < parts.writer@.end
                &&& wl.records[t] matches Some(rec)
                &&& parts.journal.1.contains_key(t)
                &&& key.registry matches Some(reg)
                &&& (g > rgen ==> wl.message(t).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(t) {
                    stored_matches_item(parts.journal.1[t], reg, t, wl.key.cells[ti as int], rec, key.same_item, wl.message(t).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[t], reg, Publication {
                        ticket: t, cell: wl.key.cells[ti as int], message: wl.message(t).unwrap(), payload: rec,
                    })
                }
            } by {
                assert(before_wl.records.contains_key(t));
                assert(wl.message(t) == before_wl.message(t));
            };
        } else {
            assert(life_of(parts, g) == life_of(before_parts, g));
            assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
        }
    };
    assert(growing_writer_valid(key, parts));
    (parts, right, vacancy)
}

/// Commits an item's Release store into the active growing chunk and global FIFO publication journal.
pub(in crate::queues) proof fn growing_publish_slot<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked wl: Life<Option<R>, E, V>,
    before_wl_parts: LifeParts<Option<R>, E, V>,
    before_wl: Life<Option<R>, E, V>,
    tracked wl_reader: GhostVar<Reader<Option<R>, E>>,
    tracked right: SlotRight,
    tracked record: R,
    tracked point: AtomicPointsTo<V>,
    word: V,
    store: StoreData,
    start: ThreadView,
    after: ThreadView,
    tracked writer: &mut PhysicalWriter,
    tracked wmeta: &mut GrowingWriterToken<R, E, V>,
    tracked pub_inst: &PublicationInstance,
) -> (tracked out: (GrowingSpscParts<R, E, V>, EnqueuedPublication<R, V>))
    requires
        old(writer).id() == key.writer, old(wmeta).id() == key.writer_meta,
        key.registry == Some(pub_inst.id()),
        old(writer)@.reserved, !old(wmeta)@.growing,
        old(wmeta)@.in_flight == Some(old(writer)@.end),
        right.position == old(writer)@.end,
        right.ticket.instance_id() == before_wl.key.registry,
        !parts.lives.contains_key(old(wmeta)@.generation),
        Life::from_parts(before_wl_parts) == before_wl,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                old(wmeta)@.generation,
                (before_wl_parts, (Ghost((before_wl.instance, old(wmeta)@.share_id, old(wmeta)@.marker_claim)), wl_reader)),
            ),
            ..parts
        }),
        wl.without_word(before_wl, before_wl.key.index(right.position)),
        (key.payload)(word), store.order == Ordering::Release,
        start.contains(old(writer)@.seen),
        start.contains(right.mark@.seen), start.contains(right.mark@.granted),
        before_wl.points.contains_key(before_wl.key.index(right.position)),
        store_release(before_wl.points[before_wl.key.index(right.position)], point, start, after,
            word, store.timestamp, store.message_view),
        (before_wl.key.records)(before_wl.key.index(right.position), Some(record), point,
            FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
    ensures
        growing_spsc_valid(key, out.0),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            end: old(writer)@.end + 1, reserved: false, seen: after, ..old(writer)@
        }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { in_flight: None, ..old(wmeta)@ }),
        out.1.registry() == pub_inst.id(),
        out.1.record() == (Publication {
            ticket: old(writer)@.end,
            cell: before_wl.key.cells[before_wl.key.index(old(writer)@.end) as int],
            message: FrontMessage { stamp: store.timestamp, word, message: store.message_view },
            payload: record,
        }),
{
    let ghost wgen = wmeta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    let ghost before_parts = GrowingSpscParts {
        lives: parts.lives.insert(wgen, (before_wl_parts, (Ghost((before_wl.instance, wmeta@.share_id, wmeta@.marker_claim)), wl_reader))), ..parts
    };
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    let ghost prior_w = writer@;
    let ghost prior_wm = wmeta@;
    assert(growing_life_valid(key, before_parts, wgen));
    assert(life_of(before_parts, wgen) == before_wl);
    let ghost msg = FrontMessage { stamp: store.timestamp, word, message: store.message_view };
    let ghost idx = before_wl.key.index(prior_w.end);
    before_wl.key.index_is_mod(prior_w.end);
    let tracked mut wl = wl;
    wl.publish(before_wl, right, Some(record), point, word, store, start, after);
    let ghost wl_inst = wl.instance;
    parts.lives.tracked_insert(wgen, (wl.pack(), (Ghost((wl_inst, prior_wm.share_id, prior_wm.marker_claim)), wl_reader)));
    let ghost pub_rec = Publication {
        ticket: prior_w.end, cell: before_wl.key.cells[idx as int], message: msg, payload: record,
    };
    ThreadView::contains_trans(after, start, prior_w.seen);
    if wgen > 0 {
        let ghost lv = prior_wm.prev_link_view.unwrap();
        ThreadView::contains_trans(after, prior_w.seen, lv);
    }
    assert forall |v: ThreadView| #[trigger] registry_empties(parts.journal.0).contains((prior_w.end, v)) implies
        !v.contains(msg.message) by {
        assert(before_wl.all_points()[idx] == before_wl.points[idx]);
        if before_wl.all_points()[idx].get_timestamp(v) matches Some(s) && s <= before_wl.empties[idx] {
            let ghost s = before_wl.all_points()[idx].get_timestamp(v).unwrap();
            wl.slot_words(idx);
            point.get_timestamp_loc(before_wl.points[idx], v);
            assert(wl.messages[idx] == Some(msg));
            assert(wl.empties[idx] == before_wl.empties[idx]);
            assert(before_wl.empties[idx] < store.timestamp);
            if v.contains(msg.message) {
                point.get_timestamp_monotonic(v, msg.message);
                assert(store.timestamp <= s);
                assert(false);
            }
        } else {
            let ghost lv = prior_wm.prev_link_view.unwrap();
            assert(!v.contains(lv));
            if v.contains(msg.message) {
                ThreadView::contains_trans(v, msg.message, lv);
                assert(false);
            }
        }
    };
    let tracked (mut reg, mut pending) = parts.journal;
    let tracked (stored, enqueued) = record_publication(pub_inst, &mut reg, pub_rec);
    pending.tracked_insert(prior_w.end, stored);
    parts.journal = (reg, pending);
    parts.released = parts.released + 1;
    prior_w.tickets.visible_later(prior_w.seen, after);
    ThreadView::contains_trans(after, prior_w.seen, before_wl.key.initial);
    ThreadView::contains_trans(after, prior_w.seen, prior_w.floor.seen);
    parts.writer.update(writer, WriterProgress {
        end: prior_w.end + 1, reserved: false, seen: after, ..prior_w
    });
    parts.writer_meta.update(wmeta, GrowingWriterMeta { in_flight: None, ..prior_wm });
    assert(life_of(parts, wgen) == wl);
    assert(wl.consumed == before_wl.consumed && wl.key == before_wl.key && wl.instance == before_wl.instance);
    if wgen == rgen && wl.consumed < before_wl.end {
        if before_wl.hold() is Loaned {
            assert(prior_w.end != before_wl.consumed);
            before_wl.live_slots_differ(prior_w.end, before_wl.consumed);
            assert(wl.message(wl.consumed) == before_wl.message(wl.consumed));
            assert(wl.all_points()[wl.key.index(wl.consumed)] == before_wl.all_points()[before_wl.key.index(before_wl.consumed)]);
        }
        if let Some(ft) = parts.front_republished {
            assert(ft != prior_w.end);
            assert(wl.state(ft) == before_wl.state(ft));
            let ghost fidx = before_wl.key.index(ft);
            before_wl.live_slots_differ(prior_w.end, ft);
            assert(wl.all_points()[fidx] == before_wl.all_points()[fidx]);
            assert(wl.messages[fidx] == before_wl.messages[fidx]);
        }
    }
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(before_parts.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(before_parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(before_parts.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |t: int| #[trigger] parts.journal.1.contains_key(t) implies t < parts.writer@.end by {
        if t != prior_w.end {
            assert(before_parts.journal.1.contains_key(t));
        }
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(before_parts, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
        assert(parts.retired[g] == before_parts.retired[g]);
        assert(parts.head == before_parts.head);
        if g == wgen {
            assert(life_of(parts, g) == wl);
            assert(wl.vacated == before_wl.vacated);
            assert forall |i: usize| i < key.slots implies
                wl.floor.contains((#[trigger] wl.all_points()[i]).hist().thread_view(wl.empties[i])) by {
                assert(before_wl.floor.contains(before_wl.all_points()[i].hist().thread_view(before_wl.empties[i])));
                if i == idx {
                    before_wl.slot_words(idx);
                    assert(wl.empties[i] == before_wl.empties[i]);
                    assert(before_wl.points[idx].hist().contains_timestamp(before_wl.empties[idx]));
                    assert(wl.points[idx].hist().get(before_wl.empties[idx]) == before_wl.points[idx].hist().get(before_wl.empties[idx]));
                }
            };
            assert forall |t: int| #[trigger] wl.records.contains_key(t) implies {
                let ti = wl.key.index(t);
                &&& t < parts.writer@.end
                &&& wl.records[t] matches Some(rec)
                &&& parts.journal.1.contains_key(t)
                &&& key.registry matches Some(r)
                &&& (g > rgen ==> wl.message(t).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(t) {
                    stored_matches_item(parts.journal.1[t], r, t, wl.key.cells[ti as int], rec, key.same_item, wl.message(t).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[t], r, Publication {
                        ticket: t, cell: wl.key.cells[ti as int], message: wl.message(t).unwrap(), payload: rec,
                    })
                }
            } by {
                if t == prior_w.end {
                    assert(parts.front_republished != Some(t));
                    assert(wl.records[t] == Some(record));
                    assert(wl.message(t) == Some(msg));
                } else {
                    assert(before_wl.records.contains_key(t));
                    if before_wl.key.index(t) == before_wl.key.index(prior_w.end) {
                        before_wl.key.same_slot_same_position(t, prior_w.end);
                    }
                    assert(wl.message(t) == before_wl.message(t));
                    assert(parts.journal.1[t] == before_parts.journal.1[t]);
                }
            };
        } else {
            assert(life_of(parts, g) == life_of(before_parts, g));
            assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
            let lf = life_of(parts, g);
            assert forall |t: int| #[trigger] lf.records.contains_key(t) implies {
                let ti = lf.key.index(t);
                &&& t < parts.writer@.end
                &&& lf.records[t] matches Some(rec)
                &&& parts.journal.1.contains_key(t)
                &&& key.registry matches Some(r)
                &&& (g > rgen ==> lf.message(t).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(t) {
                    stored_matches_item(parts.journal.1[t], r, t, lf.key.cells[ti as int], rec, key.same_item, lf.message(t).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[t], r, Publication {
                        ticket: t, cell: lf.key.cells[ti as int], message: lf.message(t).unwrap(), payload: rec,
                    })
                }
            } by {
                assert(t < prior_w.end);
                assert(t != prior_w.end);
                assert(parts.journal.1[t] == before_parts.journal.1[t]);
            };
        }
    };
    assert(growing_writer_valid(key, parts));
    (parts, enqueued)
}

/// Records an acquired consumer entry floor for the active chunk.
pub(in crate::queues) proof fn growing_record_entry<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked writer: &mut PhysicalWriter, tracked wmeta: &mut GrowingWriterToken<R, E, V>,
    tracked bound: &GhostVar<Option<HeadFloor>>,
    entry_floor: HeadFloor, after: ThreadView,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(writer).id() == key.writer, old(wmeta).id() == key.writer_meta,
        !old(writer)@.reserved, !old(wmeta)@.entered,
        bound.id() == old(wmeta)@.entry_bound,
        bound@ == Some(entry_floor),
        after.contains(old(writer)@.seen),
        after.contains(entry_floor.seen),
    ensures
        growing_spsc_valid(key, out),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { floor: entry_floor, seen: after, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { entered: true, ..old(wmeta)@ }),
        covers_head_message(out.head, entry_floor),
        entry_floor.position == 2 * old(wmeta)@.life_key.first,
{
    let ghost before_parts = parts;
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    let ghost wgen = wmeta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    parts.entry_bounds.tracked_borrow(wgen).agree(bound);
    let ghost prior_w = writer@;
    let ghost prior_wm = wmeta@;
    assert(growing_life_valid(key, parts, wgen));
    prior_w.tickets.visible_later(prior_w.seen, after);
    ThreadView::contains_trans(after, prior_w.seen, prior_wm.life_key.initial);
    if wgen > 0 {
        ThreadView::contains_trans(after, prior_w.seen, prior_wm.prev_link_view.unwrap());
    }
    parts.writer.update(writer, WriterProgress { floor: entry_floor, seen: after, ..prior_w });
    parts.writer_meta.update(wmeta, GrowingWriterMeta { entered: true, ..prior_wm });
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
        assert(parts.retired[g] == before_parts.retired[g]);
        assert(parts.head == before_parts.head);
        assert(parts.journal == before_parts.journal);
        assert(parts.writer@.end == before_parts.writer@.end);
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Withdraws tail-less `ProducerTickets` (keeping `grow_tail` inside the invariant for `size_long`)
/// and freezes the `LINK` slot to begin `sp_grow`.
pub(in crate::queues) proof fn growing_begin_grow<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked writer: &mut PhysicalWriter, tracked wmeta: &mut GrowingWriterToken<R, E, V>,
    seen: ThreadView,
) -> (tracked out: (GrowingSpscParts<R, E, V>, ProducerTickets, LinkRight, E))
    requires
        growing_spsc_valid(key, parts),
        old(writer).id() == key.writer, old(wmeta).id() == key.writer_meta,
        instance == old(wmeta)@.instance,
        !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
        2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
        old(writer)@.tickets.positions().tail == old(writer)@.tickets.positions().epoch,
        seen.contains(old(writer)@.seen),
    ensures
        growing_spsc_valid(key, out.0),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { growing: true, ..old(wmeta)@ }),
        out.1.valid(),
        !out.1.owns_tail(),
        out.1.tail_word() == old(writer)@.tickets.tail_word(),
        out.1.epoch_word() == old(writer)@.tickets.epoch_word(),
        out.1.positions() == old(writer)@.tickets.positions(),
        out.2.position == old(writer)@.end,
        out.2.ticket.instance_id() == old(wmeta)@.life_key.registry,
        seen.contains(out.2.mark@.seen),
        out.2.mark@.granted == seen,
        (old(wmeta)@.life_key.vacant)(old(wmeta)@.life_key.index(old(writer)@.end), out.3, out.2.mark@.seen),
{
    let ghost orig_parts = parts;
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    let ghost wgen = wmeta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    let ghost prior_w = writer@;
    let ghost prior_wm = wmeta@;
    assert(growing_life_valid(key, parts, wgen));
    let tracked (wl_parts, wl_meta) = parts.lives.tracked_remove(wgen);
    let ghost before_parts = GrowingSpscParts {
        lives: parts.lives.insert(wgen, (wl_parts, wl_meta)), ..parts
    };
    assert(before_parts.lives =~= orig_parts.lives);
    assert(before_parts == orig_parts);
    let tracked mut wl = Life::unpack(wl_parts, instance);
    let ghost before_wl = wl;
    assert(growing_spsc_valid(key, before_parts));
    writer_can_claim_current(key, &before_parts, &wl, seen, true);
    let tracked (slot_right, vacancy) = wl.claim(seen);
    let tracked link_right = wl.freeze(slot_right);
    parts.lives.tracked_insert(wgen, (wl.pack(), wl_meta));
    let tracked (tickets, tail_word) = parts.tickets.tracked_take().split_tail();
    parts.grow_tail = Some(tail_word);
    parts.writer.update(writer, WriterProgress { reserved: true, ..prior_w });
    parts.writer_meta.update(wmeta, GrowingWriterMeta { growing: true, ..prior_wm });
    assert(life_of(parts, wgen) == wl);
    assert(wl.key == before_wl.key);
    assert(wl.all_points() == before_wl.all_points());
    if wgen == rgen && wl.consumed < before_wl.end {
        assert(wl.state(wl.consumed) == before_wl.state(wl.consumed));
        assert(wl.message(wl.consumed) == before_wl.message(wl.consumed));
    }
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(before_parts, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        if g == wgen {
            assert(life_of(parts, g) == wl);
            assert(wl.vacated == before_wl.vacated);
            assert forall |i: usize| i < key.slots implies
                wl.floor.contains((#[trigger] wl.all_points()[i]).hist().thread_view(wl.empties[i])) by {
                assert(before_wl.floor.contains(before_wl.all_points()[i].hist().thread_view(before_wl.empties[i])));
            };
            assert forall |t: int| #[trigger] wl.records.contains_key(t) implies {
                let ti = wl.key.index(t);
                &&& t < parts.writer@.end
                &&& wl.records[t] matches Some(rec)
                &&& parts.journal.1.contains_key(t)
                &&& key.registry matches Some(reg)
                &&& (g > rgen ==> wl.message(t).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(t) {
                    stored_matches_item(parts.journal.1[t], reg, t, wl.key.cells[ti as int], rec, key.same_item, wl.message(t).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[t], reg, Publication {
                        ticket: t, cell: wl.key.cells[ti as int], message: wl.message(t).unwrap(), payload: rec,
                    })
                }
            } by {
                assert(before_wl.records.contains_key(t));
                assert(wl.message(t) == before_wl.message(t));
            };
        } else {
            assert(life_of(parts, g) == life_of(before_parts, g));
            assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
        }
    };
    assert(growing_writer_valid(key, parts));
    (parts, tickets, link_right, vacancy)
}

/// Commits the `LINK` Release store on the old chunk, updates the shared handoff metadata atomically,
/// and installs the successor chunk's `Life`.
pub(in crate::queues) proof fn growing_link_and_advance<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked wl: Life<Option<R>, E, V>,
    before_wl_parts: LifeParts<Option<R>, E, V>,
    before_wl: Life<Option<R>, E, V>,
    tracked wl_reader: GhostVar<Reader<Option<R>, E>>,
    tracked right: LinkRight,
    tracked point: AtomicPointsTo<V>,
    word: V,
    store: StoreData,
    start: ThreadView,
    after: ThreadView,
    tracked next_life: Life<Option<R>, E, V>,
    tracked next_life_reader: GhostVar<Reader<Option<R>, E>>,
    tracked next_bound: GhostVarAuth<Option<HeadFloor>>,
    next_share_id: Loc,
    next_marker_claim: Loc,
    tracked meta_auth: &mut GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    tracked writer: &mut PhysicalWriter,
    tracked wmeta: &mut GrowingWriterToken<R, E, V>,
) -> (tracked out: (GrowingSpscParts<R, E, V>, Ghost<HandoffMeta<R, E, V>>))
    requires
        old(writer).id() == key.writer, old(wmeta).id() == key.writer_meta,
        old(meta_auth).id() == key.handoff_meta,
        old(writer)@.reserved, old(wmeta)@.growing,
        before_wl.frozen == Some(old(writer)@.end),
        right.position == old(writer)@.end,
        right.ticket.instance_id() == before_wl.key.registry,
        !parts.lives.contains_key(old(wmeta)@.generation),
        Life::from_parts(before_wl_parts) == before_wl,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                old(wmeta)@.generation,
                (before_wl_parts, (Ghost((before_wl.instance, old(wmeta)@.share_id, old(wmeta)@.marker_claim)), wl_reader)),
            ),
            ..parts
        }),
        wl.without_word(before_wl, before_wl.key.index(right.position)),
        word == key.link, store.order == Ordering::Release,
        start.contains(old(writer)@.seen),
        start.contains(right.mark@.seen), start.contains(right.mark@.granted),
        start.contains(next_life.key.initial),
        before_wl.points.contains_key(before_wl.key.index(right.position)),
        store_release(before_wl.points[before_wl.key.index(right.position)], point, start, after,
            word, store.timestamp, store.message_view),
        (before_wl.key.link_records)(before_wl.key.index(right.position), None, point,
            FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        next_life.valid(),
        next_life.loaned_word.is_none(),
        next_life.key.slots() == key.slots as int,
        next_life.key.empty == key.vacancy,
        next_life.key.full == key.payload,
        next_life.key.link == key.link,
        next_life.key.first == old(writer)@.end,
        next_life.consumed == old(writer)@.end,
        next_life.end == old(writer)@.end,
        next_life.floor == next_life.key.initial,
        next_life.frozen.is_none(),
        next_life.records == Map::<int, Option<R>>::empty(),
        next_life_reader.id() == next_life.key.reader,
        next_life_reader@ == next_life.reader@,
        forall |i: usize| i < key.slots && #[trigger] next_life.vacated.contains_key(i) ==>
            next_life.vacated[i].ticket < next_life.key.first,
        forall |i: usize| i < key.slots ==>
            next_life.floor.contains((#[trigger] next_life.all_points()[i]).hist().thread_view(next_life.empties[i])),
        next_bound@.is_none(),
    ensures
        growing_spsc_valid(key, out.0),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { seen: after, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta {
            generation: old(wmeta)@.generation + 1,
            life_key: next_life.key,
            instance: next_life.instance,
            entry_bound: next_bound.id(),
            share_id: next_share_id,
            marker_claim: next_marker_claim,
            entered: false,
            growing: true,
            in_flight: None,
            prev_link_view: Some(store.message_view),
        }),
        !old(meta_auth)@.contains_key(old(wmeta)@.generation),
        final(meta_auth).id() == old(meta_auth).id(),
        final(meta_auth)@ == old(meta_auth)@.insert(old(wmeta)@.generation, out.1@),
        out.1@ == (HandoffMeta {
            position: old(writer)@.end,
            link_stamp: store.timestamp,
            link_word: word,
            link_view: store.message_view,
            link_cell: before_wl.key.cells[before_wl.key.index(old(writer)@.end) as int],
            old_share_id: old(wmeta)@.share_id,
            old_marker_claim: old(wmeta)@.marker_claim,
            next_first: next_life.key.first,
            next_initial: next_life.key.initial,
            next_cells: next_life.key.cells,
            next_vacant: next_life.key.vacant,
            next_records: next_life.key.records,
            next_link_records: next_life.key.link_records,
            next_entry_bound: next_bound.id(),
            next_instance: next_life.instance,
            next_share_id,
            next_marker_claim,
        }),
{
    let ghost wgen = wmeta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    let ghost ngen = (wgen + 1) as nat;
    let ghost old_share_id = wmeta@.share_id;
    let ghost old_marker_claim = wmeta@.marker_claim;
    let ghost before_parts = GrowingSpscParts {
        lives: parts.lives.insert(wgen, (before_wl_parts, (Ghost((before_wl.instance, old_share_id, old_marker_claim)), wl_reader))), ..parts
    };
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    meta_auth.agree(&parts.handoff_meta);
    let ghost prior_w = writer@;
    assert(growing_life_valid(key, before_parts, wgen));
    assert(life_of(before_parts, wgen) == before_wl);
    assert(!meta_auth@.contains_key(wgen));
    assert(2 * before_wl.key.first < 2 * prior_w.end) by {
        if wmeta@.entered {
            assert(2 * before_wl.key.first <= prior_w.floor.position);
            assert(prior_w.tickets.positions().epoch == prior_w.floor.position + key.window_size());
        } else {
            assert(prior_w.tickets.positions().epoch == 2 * before_wl.key.first + key.window_size());
        }
    };
    let tracked mut wl = wl;
    wl.link(before_wl, right, None, point, word, store, start, after);
    let ghost wl_inst = wl.instance;
    let ghost nl_inst = next_life.instance;
    let ghost nb_id = next_bound.id();
    let ghost meta = HandoffMeta {
        position: prior_w.end,
        link_stamp: store.timestamp,
        link_word: word,
        link_view: store.message_view,
        link_cell: before_wl.key.cells[before_wl.key.index(prior_w.end) as int],
        old_share_id,
        old_marker_claim,
        next_first: next_life.key.first,
        next_initial: next_life.key.initial,
        next_cells: next_life.key.cells,
        next_vacant: next_life.key.vacant,
        next_records: next_life.key.records,
        next_link_records: next_life.key.link_records,
        next_entry_bound: nb_id,
        next_instance: nl_inst,
        next_share_id,
        next_marker_claim,
    };
    parts.lives.tracked_insert(wgen, (wl.pack(), (Ghost((wl_inst, old_share_id, old_marker_claim)), wl_reader)));
    parts.lives.tracked_insert(ngen, (next_life.pack(), (Ghost((nl_inst, next_share_id, next_marker_claim)), next_life_reader)));
    parts.entry_bounds.tracked_insert(ngen, next_bound);
    parts.retired.tracked_insert(ngen, Map::tracked_empty());
    let ghost next_handoff_meta = parts.handoff_meta@.insert(wgen, meta);
    meta_auth.update(&mut parts.handoff_meta, next_handoff_meta);
    ThreadView::contains_trans(after, start, prior_w.seen);
    ThreadView::contains_trans(after, start, next_life.key.initial);
    ThreadView::contains_trans(store.message_view, start, next_life.key.initial);
    if wgen > 0 {
        let ghost prev_lv = wmeta@.prev_link_view.unwrap();
        ThreadView::contains_trans(after, prior_w.seen, prev_lv);
    }
    let ghost link_idx = before_wl.key.index(prior_w.end);
    before_wl.key.index_is_mod(prior_w.end);
    assert forall |t: int, v: ThreadView| #[trigger] registry_empties(parts.journal.0).contains((t, v)) implies {
        &&& t <= prior_w.end
        &&& (t == prior_w.end ==> !v.contains(meta.link_view))
    } by {
        if t == prior_w.end {
            assert(before_wl.all_points()[link_idx] == before_wl.points[link_idx]);
            if before_wl.all_points()[link_idx].get_timestamp(v) matches Some(s) && s <= before_wl.empties[link_idx] {
                let ghost s = before_wl.all_points()[link_idx].get_timestamp(v).unwrap();
                wl.slot_words(link_idx);
                point.get_timestamp_loc(before_wl.points[link_idx], v);
                assert(wl.empties[link_idx] == before_wl.empties[link_idx]);
                assert(wl.messages[link_idx] == Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view }));
                assert(before_wl.empties[link_idx] < store.timestamp);
                if v.contains(meta.link_view) {
                    point.get_timestamp_monotonic(v, meta.link_view);
                    assert(store.timestamp <= s);
                    assert(false);
                }
            } else {
                let ghost prev_lv = wmeta@.prev_link_view.unwrap();
                assert(!v.contains(prev_lv));
                if v.contains(meta.link_view) {
                    ThreadView::contains_trans(v, meta.link_view, prev_lv);
                    assert(false);
                }
            }
        }
    };
    prior_w.tickets.visible_later(prior_w.seen, after);
    ThreadView::contains_trans(after, prior_w.seen, prior_w.floor.seen);
    head_past_start_means_same_generation(key, before_parts);
    assert(prior_w.floor.position <= 2 * prior_w.end) by {
        assert(covers_head_message(parts.head, prior_w.floor));
        assert(parts.head.positions().contains_key(prior_w.floor.stamp));
        assert(parts.head.word().hist().contains_timestamp(prior_w.floor.stamp));
        assert(prior_w.floor.stamp <= parts.head.tip());
        assert(parts.head.positions()[prior_w.floor.stamp] <= parts.head.positions()[parts.head.tip()]);
        assert(parts.head.positions()[parts.head.tip()] % 2 == 0);
        assert(prior_w.floor.position <= 2 * (parts.head.positions()[parts.head.tip()] / 2));
    };
    parts.writer.update(writer, WriterProgress { seen: after, ..prior_w });
    parts.writer_meta.update(wmeta, GrowingWriterMeta {
        generation: ngen,
        life_key: next_life.key,
        instance: nl_inst,
        entry_bound: nb_id,
        share_id: next_share_id,
        marker_claim: next_marker_claim,
        entered: false,
        growing: true,
        in_flight: None,
        prev_link_view: Some(store.message_view),
    });
    assert(life_of(parts, wgen) == wl);
    assert(life_of(parts, ngen) == next_life);
    assert(wl.consumed == before_wl.consumed && wl.key == before_wl.key && wl.instance == before_wl.instance);
    if wgen == rgen && wl.consumed < before_wl.end {
        if before_wl.hold() is Loaned {
            assert(prior_w.end != before_wl.consumed);
            before_wl.live_slots_differ(prior_w.end, before_wl.consumed);
            assert(wl.message(wl.consumed) == before_wl.message(wl.consumed));
            assert(wl.all_points()[wl.key.index(wl.consumed)] == before_wl.all_points()[before_wl.key.index(before_wl.consumed)]);
        }
        if let Some(ft) = parts.front_republished {
            assert(ft != prior_w.end);
            assert(wl.state(ft) == before_wl.state(ft));
            let ghost fidx = before_wl.key.index(ft);
            before_wl.live_slots_differ(prior_w.end, ft);
            assert(wl.all_points()[fidx] == before_wl.all_points()[fidx]);
            assert(wl.messages[fidx] == before_wl.messages[fidx]);
        }
    }
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= ngen by {
        if g != ngen {
            assert(before_parts.lives.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= ngen by {
        if g != ngen {
            assert(before_parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= ngen by {
        if g != ngen {
            assert(before_parts.retired.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < ngen by {
        if g != wgen {
            assert(before_parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
        }
    };
    assert forall |g: nat| rgen <= g < ngen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        if g == wgen {
            assert(parts.handoff_meta@[g] == meta);
            assert(life_of(parts, g) == wl);
            assert(life_of(parts, ngen) == next_life);
        } else {
            assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
            assert(life_of(parts, g) == life_of(before_parts, g));
            assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
            assert(life_of(parts, (g + 1) as nat).instance == life_of(before_parts, (g + 1) as nat).instance);
        }
    };
    assert forall |g: nat| rgen <= g <= ngen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        if g == ngen {
            assert(life_of(parts, g) == next_life);
            assert(parts.entry_bounds[ngen]@ == None::<HeadFloor>);
            assert(parts.retired[ngen] == Map::<usize, Ghost<SlotRetirement>>::empty());
            assert(next_life.records == Map::<int, Option<R>>::empty());
            assert(next_life.hold() is Free);
        } else if g == wgen {
            assert(growing_life_valid(key, before_parts, g));
            assert(life_of(parts, g) == wl);
            assert(wl.vacated == before_wl.vacated);
            assert forall |i: usize| i < key.slots implies
                wl.floor.contains((#[trigger] wl.all_points()[i]).hist().thread_view(wl.empties[i])) by {
                assert(before_wl.floor.contains(before_wl.all_points()[i].hist().thread_view(before_wl.empties[i])));
                if i == before_wl.key.index(prior_w.end) {
                    before_wl.slot_words(i);
                    assert(wl.empties[i] == before_wl.empties[i]);
                    assert(before_wl.points[i].hist().contains_timestamp(before_wl.empties[i]));
                    assert(wl.points[i].hist().get(before_wl.empties[i]) == before_wl.points[i].hist().get(before_wl.empties[i]));
                }
            };
            assert(wl.frozen == Some(next_life.key.first));
            assert(wl.state(wl.frozen.unwrap()) is Linked);
            assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
            assert(parts.retired[g] == before_parts.retired[g]);
            assert forall |t: int| #[trigger] wl.records.contains_key(t) implies {
                let ti = wl.key.index(t);
                &&& t < parts.writer@.end
                &&& wl.records[t] matches Some(rec)
                &&& parts.journal.1.contains_key(t)
                &&& key.registry matches Some(r)
                &&& (g > rgen ==> wl.message(t).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(t) {
                    stored_matches_item(parts.journal.1[t], r, t, wl.key.cells[ti as int], rec, key.same_item, wl.message(t).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[t], r, Publication {
                        ticket: t, cell: wl.key.cells[ti as int], message: wl.message(t).unwrap(), payload: rec,
                    })
                }
            } by {
                assert(before_wl.records.contains_key(t));
                if before_wl.key.index(t) == before_wl.key.index(prior_w.end) {
                    before_wl.key.same_slot_same_position(t, prior_w.end);
                }
                assert(wl.message(t) == before_wl.message(t));
            };
        } else {
            assert(growing_life_valid(key, before_parts, g));
            assert(life_of(parts, g) == life_of(before_parts, g));
            assert(life_of(parts, (g + 1) as nat).key == life_of(before_parts, (g + 1) as nat).key);
            assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
            assert(parts.retired[g] == before_parts.retired[g]);
            assert(parts.head == before_parts.head);
        }
    };
    assert(growing_writer_valid(key, parts));
    (parts, Ghost(meta))
}

/// Completes `sp_grow` by rejoining `grow_tail` into `ProducerTickets` after `advance_linked_chunk`.
pub(in crate::queues) proof fn growing_finish_grow<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked mut tickets: ProducerTickets, after: ThreadView,
    tracked writer: &mut PhysicalWriter, tracked wmeta: &mut GrowingWriterToken<R, E, V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(writer).id() == key.writer, old(wmeta).id() == key.writer_meta,
        old(writer)@.reserved, old(wmeta)@.growing, !old(wmeta)@.entered,
        old(wmeta)@.life_key.first == old(writer)@.end,
        tickets.valid(), !tickets.owns_tail(), !tickets.positions().bounded,
        tickets.positions().head == key.head,
        tickets.tail_word() == old(writer)@.tickets.tail_word(),
        tickets.epoch_word().loc() == key.epoch,
        tickets.positions().window == key.window_size(),
        tickets.positions().first == key.first_marker,
        tickets.positions().pending.is_none(),
        tickets.positions().tail == 2 * old(writer)@.end,
        tickets.positions().epoch == 2 * old(writer)@.end + key.window_size(),
        tickets.visible(after),
        after.contains(old(writer)@.seen),
    ensures
        growing_spsc_valid(key, out),
        final(writer).id() == old(writer).id(),
        final(writer)@.tickets.valid(),
        final(writer)@.tickets.owns_tail(),
        final(writer)@.tickets.tail_word() == tickets.tail_word(),
        final(writer)@.tickets.epoch_word() == tickets.epoch_word(),
        final(writer)@.tickets.positions() == tickets.positions(),
        final(writer)@ == (WriterProgress {
            tickets: final(writer)@.tickets, reserved: false, seen: after, ..old(writer)@
        }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { growing: false, ..old(wmeta)@ }),
{
    let ghost before_parts = parts;
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    let ghost prior_w = writer@;
    let ghost prior_wm = wmeta@;
    let ghost wgen = wmeta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    assert(key.window_size() >= 2);
    assert(life_of(parts, wgen).frozen.is_none());
    ThreadView::contains_trans(after, prior_w.seen, prior_wm.life_key.initial);
    ThreadView::contains_trans(after, prior_w.seen, prior_w.floor.seen);
    if wgen > 0 {
        ThreadView::contains_trans(after, prior_w.seen, prior_wm.prev_link_view.unwrap());
    }
    let tracked grow_tail = parts.grow_tail.tracked_take();
    let tracked tickets = tickets.rejoin_tail(grow_tail);
    let ghost full_tickets = tickets;
    parts.tickets = Some(tickets);
    parts.writer.update(writer, WriterProgress { tickets: full_tickets, reserved: false, seen: after, ..prior_w });
    parts.writer_meta.update(wmeta, GrowingWriterMeta { growing: false, ..prior_wm });
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
        assert(parts.retired[g] == before_parts.retired[g]);
        assert(parts.head == before_parts.head);
        assert(parts.journal == before_parts.journal);
        assert(parts.writer@.end == before_parts.writer@.end);
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Commits a tail Release for `count >= 1` already-published items in the active growing chunk.
pub(in crate::queues) proof fn growing_commit_tail<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked tickets: ProducerTickets, prior_tickets: ProducerTickets,
    count: nat, after: ThreadView,
    tracked writer: &mut PhysicalWriter,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        old(writer).id() == key.writer, !old(writer)@.reserved,
        parts.tickets.is_none(),
        growing_spsc_valid(key, GrowingSpscParts { tickets: Some(prior_tickets), ..parts }),
        0 < count <= parts.released,
        tickets.valid(), tickets.owns_tail(), tickets.visible(after),
        tickets.positions().bounded == prior_tickets.positions().bounded,
        tickets.positions().head == prior_tickets.positions().head,
        tickets.positions().window == prior_tickets.positions().window,
        tickets.positions().first == prior_tickets.positions().first,
        tickets.positions().current == prior_tickets.positions().current,
        tickets.positions().pending.is_none(),
        tickets.positions().epoch == prior_tickets.positions().epoch,
        tickets.positions().tail == prior_tickets.positions().tail + 2 * count,
        tickets.tail_word().loc() == key.tail,
        tickets.epoch_word().loc() == key.epoch,
        after.contains(old(writer)@.seen),
    ensures
        growing_spsc_valid(key, out),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { tickets, seen: after, ..old(writer)@ }),
{
    let ghost before_parts = GrowingSpscParts { tickets: Some(prior_tickets), ..parts };
    parts.writer.agree(writer);
    let ghost prior_w = writer@;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    ThreadView::contains_trans(after, prior_w.seen, parts.writer_meta@.life_key.initial);
    ThreadView::contains_trans(after, prior_w.seen, prior_w.floor.seen);
    if wgen > 0 {
        ThreadView::contains_trans(after, prior_w.seen, parts.writer_meta@.prev_link_view.unwrap());
    }
    parts.tickets = Some(tickets);
    parts.released = (parts.released - count) as nat;
    parts.writer.update(writer, WriterProgress { tickets, seen: after, ..prior_w });
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
        assert(parts.retired[g] == before_parts.retired[g]);
        assert(parts.head == before_parts.head);
        assert(parts.journal == before_parts.journal);
        assert(parts.writer@.end == before_parts.writer@.end);
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Records a pending head Acquire for credit renewal in an entered growing chunk.
pub(in crate::queues) proof fn growing_record_head_sample<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked writer: &mut PhysicalWriter,
    floor: HeadFloor,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(writer).id() == key.writer,
        !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
        parts.writer_meta@.entered,
        2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
        old(writer)@.tickets.positions().epoch == old(writer)@.tickets.positions().tail,
        covers_head_message(parts.head, floor),
        old(writer)@.floor.position <= floor.position <= parts.head.positions()[parts.head.tip()],
    ensures
        growing_spsc_valid(key, out),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            pending_refresh: if floor.position > old(writer)@.floor.position { Some(floor) } else { None },
            ..old(writer)@
        }),
        parts.head.positions()[parts.head.tip()] <= old(writer)@.tickets.positions().tail,
{
    let ghost before_parts = parts;
    parts.writer.agree(writer);
    let ghost prior_w = writer@;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    head_past_start_means_same_generation(key, parts);
    assert(parts.released == 0);
    assert(parts.head.positions()[parts.head.tip()] <= prior_w.tickets.positions().tail);
    if floor.position > prior_w.floor.position {
        parts.writer.update(writer, WriterProgress { pending_refresh: Some(floor), ..prior_w });
    }
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
        assert(parts.retired[g] == before_parts.retired[g]);
        assert(parts.head == before_parts.head);
        assert(parts.journal == before_parts.journal);
        assert(parts.writer@.end == before_parts.writer@.end);
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Installs the renewed credit epoch justified by a pending head Acquire in an entered growing chunk.
pub(in crate::queues) proof fn growing_install_credit<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked tickets: ProducerTickets, prior_tickets: ProducerTickets,
    after: ThreadView,
    tracked writer: &mut PhysicalWriter,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        old(writer).id() == key.writer,
        old(writer)@.pending_refresh.is_some(),
        parts.tickets.is_none(),
        growing_spsc_valid(key, GrowingSpscParts { tickets: Some(prior_tickets), ..parts }),
        tickets.valid(), tickets.owns_tail(), tickets.visible(after),
        tickets.positions().bounded == prior_tickets.positions().bounded,
        tickets.positions().head == prior_tickets.positions().head,
        tickets.positions().window == prior_tickets.positions().window,
        tickets.positions().first == prior_tickets.positions().first,
        tickets.positions().current == prior_tickets.positions().current,
        tickets.positions().pending.is_none(),
        tickets.positions().tail == prior_tickets.positions().tail,
        tickets.positions().epoch == old(writer)@.pending_refresh.unwrap().position + key.window_size(),
        tickets.tail_word() == prior_tickets.tail_word(),
        tickets.epoch_word().loc() == key.epoch,
        after.contains(old(writer)@.seen),
        after.contains(old(writer)@.pending_refresh.unwrap().seen),
    ensures
        growing_spsc_valid(key, out),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            tickets, seen: after, floor: old(writer)@.pending_refresh.unwrap(),
            pending_refresh: None, ..old(writer)@
        }),
{
    let ghost before_parts = GrowingSpscParts { tickets: Some(prior_tickets), ..parts };
    parts.writer.agree(writer);
    let ghost prior_w = writer@;
    let ghost floor = prior_w.pending_refresh.unwrap();
    let ghost wgen = parts.writer_meta@.generation;
    let ghost rgen = parts.reader_meta@.generation;
    ThreadView::contains_trans(after, prior_w.seen, parts.writer_meta@.life_key.initial);
    if wgen > 0 {
        ThreadView::contains_trans(after, prior_w.seen, parts.writer_meta@.prev_link_view.unwrap());
    }
    parts.tickets = Some(tickets);
    parts.writer.update(writer, WriterProgress {
        tickets, seen: after, floor, pending_refresh: None, ..prior_w
    });
    assert(parts.lives == before_parts.lives);
    assert(parts.entry_bounds == before_parts.entry_bounds);
    assert(parts.retired == before_parts.retired);
    assert(parts.journal == before_parts.journal);
    assert(parts.head == before_parts.head);
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
        assert(life_of(parts, g) == life_of(before_parts, g));
        assert(parts.entry_bounds[g] == before_parts.entry_bounds[g]);
        assert(parts.retired[g] == before_parts.retired[g]);
        assert(parts.writer@.end == before_parts.writer@.end);
    };
    assert(growing_writer_valid(key, parts));
    parts
}

} // verus!
