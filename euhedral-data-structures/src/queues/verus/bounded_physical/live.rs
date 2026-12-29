// verus: proven
//! Live producer progress and the consumer's affine handback.

use super::parked::{
    ParkedReceipt, ParkedSlot, parked_front_id, parked_front_token, parked_mark_id, parked_park,
    parked_reader, parked_unpark, parked_update_front, parked_well_formed,
};
use super::publications::{
    ActivePublications, active_matches, record_claimed, record_claimed_spsc, record_unclaimed,
    snapshot,
};
use super::{
    PhysicalInterval, PhysicalInvariant, PhysicalKey, PhysicalParts, PhysicalReader,
    advance_claim_view, agrees_with_window, all_cells, cell_valid, current, distinct_slots,
    finish_clear, pack_physical, physical_parts_valid, receive, vacancy_origin,
};
use crate::queues::sp_access::verus::{HeadFloor, ProducerTickets};
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::front_history::{
    FrontMessage, FrontRead, classify_acquire, clear_visible_front, record_publication,
    visible_front,
};
use crate::queues::verus::publication_registry::{
    ClaimedPublication, EmptyObservation, PublicationInstance, record_empty_published,
    record_empty_unpublished, registry_empties,
};
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
    store_release,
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

pub ghost struct WriterProgress {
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
                || parts.1.1.1.0.0@.seen.contains(parts.1.1.0@[i].1.message)
        &&& forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) ==> {
            let win = Window::from_parts(parts.0);
            let idx = key.index(t);
            &&& t <= win.end()
            &&& (t == win.end() ==> {
                let cell = all_cells(parts.1.0, parts.1.1.1.0.1@)[idx];
                cell.0.get_timestamp(v) matches Some(s) && s <= cell.1@.0
            })
        }
        &&& parts.1.1.1.0.0@.republished ==> {
            let idx = key.index(parts.1.1.1.0.0@.ticket);
            let cell = all_cells(parts.1.0, parts.1.1.1.0.1@)[idx];
            &&& parts.1.1.0@.contains_key(idx)
            &&& parts.1.1.0@[idx].0 == parts.1.1.1.0.0@.ticket
            &&& cell.0.get_timestamp(parts.1.1.1.0.0@.seen) matches Some(s)
                && parts.1.1.0@[idx].1.stamp <= s
        }
        &&& parked_well_formed(parked) && parked_mark_id(parked) == key.parking
        &&& parked_front_id(parked) == key.front_park
        &&& parked_front_token(parked).is_some() == Window::from_parts(parts.0).parked_claim
        &&& parked_front_token(parked) matches Some((pv, (t, fc))) ==> {
            let win = Window::from_parts(parts.0);
            let idx = key.index(win.first() - 1);
            &&& t == win.first() - 1
            &&& parts.1.1.1.0.0@.seen.contains(pv)
            &&& win.claim matches Some(c)
            &&& fc == super::FrontClaim {
                slot: c.loc,
                stamp: c.stamp,
                history: (key.claim_history)(parts.1.0[idx].0),
            }
        }
        &&& parked_reader(parked).is_some() == parts.1.1.1.0.0@.parked
        &&& parked_reader(parked) matches Some(reader) ==> {
            &&& reader.id() == key.reader
            &&& reader@ == parts.1.1.1.0.0@
            &&& !reader@.claimed()
            &&& !reader@.taken
            &&& !reader@.front_parked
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
            ==> live.1.0@.seen.contains(live.0.1.1.0@[i].1.message)
                || live.0.1.1.1.0.0@.seen.contains(live.0.1.1.0@[i].1.message),
        forall |t: int, v: ThreadView| #[trigger] registry_empties(live.1.1.1.0).contains((t, v)) ==> {
            let win = Window::from_parts(live.0.0);
            let idx = key.index(t);
            &&& t <= win.end()
            &&& (t == win.end() ==> {
                let cell = all_cells(live.0.1.0, live.0.1.1.1.0.1@)[idx];
                cell.0.get_timestamp(v) matches Some(s) && s <= cell.1@.0
            })
        },
        live.0.1.1.1.0.0@.republished ==> {
            let idx = key.index(live.0.1.1.1.0.0@.ticket);
            let cell = all_cells(live.0.1.0, live.0.1.1.1.0.1@)[idx];
            &&& live.0.1.1.0@.contains_key(idx)
            &&& live.0.1.1.0@[idx].0 == live.0.1.1.1.0.0@.ticket
            &&& cell.0.get_timestamp(live.0.1.1.1.0.0@.seen) matches Some(s)
                && live.0.1.1.0@[idx].1.stamp <= s
        },
        parked_well_formed(live.1.1.0) && parked_mark_id(live.1.1.0) == key.parking,
        parked_front_id(live.1.1.0) == key.front_park,
        parked_front_token(live.1.1.0).is_some() == Window::from_parts(live.0.0).parked_claim,
        parked_front_token(live.1.1.0) matches Some((pv, (t, fc))) ==> {
            let win = Window::from_parts(live.0.0);
            let idx = key.index(win.first() - 1);
            &&& t == win.first() - 1
            &&& live.0.1.1.1.0.0@.seen.contains(pv)
            &&& win.claim matches Some(c)
            &&& fc == super::FrontClaim {
                slot: c.loc,
                stamp: c.stamp,
                history: (key.claim_history)(live.0.1.0[idx].0),
            }
        },
        parked_reader(live.1.1.0).is_some() == live.0.1.1.1.0.0@.parked,
        parked_reader(live.1.1.0) matches Some(reader) ==> {
            &&& reader.id() == key.reader
            &&& reader@ == live.0.1.1.1.0.0@
            &&& !reader@.claimed()
            &&& !reader@.taken
            &&& !reader@.front_parked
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
            ==> writer@.seen.contains(parts.1.1.0@[i].1.message)
                || parts.1.1.1.0.0@.seen.contains(parts.1.1.0@[i].1.message),
        forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) ==> {
            let win = Window::from_parts(parts.0);
            let idx = key.index(t);
            &&& t <= win.end()
            &&& (t == win.end() ==> {
                let cell = all_cells(parts.1.0, parts.1.1.1.0.1@)[idx];
                cell.0.get_timestamp(v) matches Some(s) && s <= cell.1@.0
            })
        },
        parts.1.1.1.0.0@.republished ==> {
            let idx = key.index(parts.1.1.1.0.0@.ticket);
            let cell = all_cells(parts.1.0, parts.1.1.1.0.1@)[idx];
            &&& parts.1.1.0@.contains_key(idx)
            &&& parts.1.1.0@[idx].0 == parts.1.1.1.0.0@.ticket
            &&& cell.0.get_timestamp(parts.1.1.1.0.0@.seen) matches Some(s)
                && parts.1.1.0@[idx].1.stamp <= s
        },
        parked_well_formed(parked) && parked_mark_id(parked) == key.parking,
        parked_front_id(parked) == key.front_park,
        parked_front_token(parked).is_some() == Window::from_parts(parts.0).parked_claim,
        parked_front_token(parked) matches Some((pv, (t, fc))) ==> {
            let win = Window::from_parts(parts.0);
            let idx = key.index(win.first() - 1);
            &&& t == win.first() - 1
            &&& parts.1.1.1.0.0@.seen.contains(pv)
            &&& win.claim matches Some(c)
            &&& fc == super::FrontClaim {
                slot: c.loc,
                stamp: c.stamp,
                history: (key.claim_history)(parts.1.0[idx].0),
            }
        },
        parked_reader(parked).is_some() == parts.1.1.1.0.0@.parked,
        parked_reader(parked) matches Some(reader) ==> reader.id() == key.reader
            && reader@ == parts.1.1.1.0.0@ && !reader@.claimed() && !reader@.taken && !reader@.front_parked,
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
        old(reader).id() == key.reader, old(reader)@.at_published_head(), !old(reader)@.republished, !old(reader)@.parked, !old(reader)@.front_parked,
        before.contains(old(reader)@.seen), read.order == Ordering::Acquire,
        load_acquire(live.0.1.0[key.index(old(reader)@.ticket)].0,
            before, after, observed, read.timestamp, read.message_view),
    ensures
        LiveInterval::inv(key, out.0), out.0.1.0 == live.1.0,
        out.0.0.1.0 == live.0.1.0,
        final(reader).id() == old(reader).id(), !final(reader)@.parked,
        final(reader)@.published == old(reader)@.published,
        final(reader)@.seen == old(reader)@.seen, !final(reader)@.loaned(),
        !final(reader)@.taken, !final(reader)@.republished, !final(reader)@.front_parked,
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
            &&& claim.ready(out.2@.publication.unwrap().message)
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
    if read.timestamp != cell.1@.0 {
        ThreadView::contains_trans(after, before, cell.1@.1);
        visible_front(
            cell.0, cell.1@.0, key.vacancy, full.unwrap(), cell.1@.1, after,
        );
    }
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

/// Transfers the observed front for any SPSC consumer cursor (including mid-batch or republished fronts).
pub(in crate::queues) proof fn receive_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked pub_inst: &PublicationInstance,
    tracked reader: &mut PhysicalReader, before: ThreadView, after: ThreadView,
    observed: V, read: LoadData,
) -> (tracked out: (
    LiveParts<R, E, V>,
    Option<R>,
    Ghost<FrontRead<V>>,
    Option<ClaimedPublication<R, V>>,
    Option<EmptyObservation>,
))
    requires
        LiveInterval::inv(key, live),
        key.registry == Some(pub_inst.id()),
        old(reader).id() == key.reader,
        !old(reader)@.claimed(), !old(reader)@.taken, !old(reader)@.loaned(), !old(reader)@.parked, !old(reader)@.front_parked,
        before.contains(old(reader)@.seen), read.order == Ordering::Acquire,
        load_acquire(live.0.1.0[key.index(old(reader)@.ticket)].0,
            before, after, observed, read.timestamp, read.message_view),
    ensures
        LiveInterval::inv(key, out.0), out.0.1.0 == live.1.0,
        out.0.0.1.0 == live.0.1.0,
        final(reader).id() == old(reader).id(), !final(reader)@.parked,
        final(reader)@.published == old(reader)@.published,
        final(reader)@.seen == old(reader)@.seen, !final(reader)@.loaned(), !final(reader)@.taken,
        !final(reader)@.front_parked,
        out.2@.at(key.window.cells[key.index(old(reader)@.ticket) as int],
            old(reader)@.ticket, key.index(old(reader)@.ticket), key.vacancy, before, after),
        out.2@.follows_vacancy_floor(old(reader)@.seen),
        out.2@.point == live.0.1.0[key.index(old(reader)@.ticket)].0,
        out.2@.word == observed, out.2@.read == read,
        observed == key.vacancy || (key.payload)(observed),
        old(reader)@.republished ==> out.1.is_some(),
        out.1.is_none() == out.2@.publication.is_none(),
        out.1.is_none() == out.3.is_none(),
        out.1.is_none() == out.4.is_some(),
        out.3 matches Some(claim) ==> {
            &&& Some(claim.registry()) == key.registry
            &&& claim.record().ticket == out.2@.ticket
            &&& claim.record().cell == out.2@.point.loc()
            &&& claim.ready(out.2@.publication.unwrap().message)
            &&& if old(reader)@.republished {
                &&& (key.same_item)(claim.record().payload, out.1.unwrap())
                &&& out.2@.publication.unwrap().message.contains(claim.record().message.message)
            } else {
                &&& claim.record().message == out.2@.publication.unwrap()
                &&& claim.record().payload == out.1.unwrap()
            }
        },
        out.4 matches Some(empty) ==> {
            &&& empty.registry() == pub_inst.id()
            &&& empty.ticket() == old(reader)@.ticket
            &&& empty.observed_from() == before
        },
        out.1.is_none() ==> final(reader)@ == old(reader)@ && out.0.0 == live.0,
        out.1.is_some() ==> {
            &&& !final(reader)@.republished
            &&& final(reader)@.ticket == old(reader)@.ticket + 1
            &&& final(reader)@.claim == Some(super::FrontClaim {
                slot: out.2@.point.loc(), stamp: read.timestamp, history: (key.claim_history)(out.2@.point),
            })
            &&& (key.records)(out.2@.index, out.1.unwrap(), out.2@.point, out.2@.publication.unwrap())
        },
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (parked, mut journal))) = live;
    parts.1.1.1.0.0.agree(reader);
    let ghost ticket = reader@.ticket;
    let ghost index = key.index(ticket);
    let ghost cell = parts.1.0[index];
    let ghost full = current(parts.1.1.0@, index);
    let ghost was_repub = reader@.republished;
    assert(cell_valid(key, index, cell, full, reader@.seen));
    cell.0.get_timestamp_monotonic(reader@.seen, cell.1@.1);
    cell.0.get_timestamp_monotonic(before, cell.1@.1);
    classify_acquire(cell.0, before, after, cell.1@.0, key.vacancy, full, observed, read);
    if read.timestamp != cell.1@.0 {
        ThreadView::contains_trans(after, before, cell.1@.1);
        visible_front(
            cell.0, cell.1@.0, key.vacancy, full.unwrap(), cell.1@.1, after,
        );
    }
    if read.timestamp == cell.1@.0 && was_repub {
        assert(parts.1.1.0@.contains_key(index));
        assert(full == Some(parts.1.1.0@[index].1));
        cell.0.get_timestamp_monotonic(before, reader@.seen);
        assert(parts.1.1.0@[index].1.stamp <= read.timestamp);
        assert(cell.1@.0 < parts.1.1.0@[index].1.stamp);
        assert(false);
    }
    let ghost receipt = FrontRead {
        point: cell.0, ticket, index, word: observed,
        before, after, read, empty: cell.1@.0, current: full,
        publication: if read.timestamp == cell.1@.0 { None } else { full },
    };
    let ghost prior = parts;
    let ghost prior_win = Window::from_parts(prior.0);
    let tracked (next, right) = receive(key, parts, reader, before, after, observed, read);
    physical_parts_valid(key, next);
    next.1.1.1.0.0.agree(reader);
    let tracked (journal, claim, empty_obs) = if right.is_some() {
        let tracked (journal, claim) = record_claimed_spsc(key, prior, next, journal, key.registry.unwrap(), ticket);
        (journal, Some(claim), None)
    } else {
        assert(!was_repub);
        assert(ticket == prior_win.first());
        assert(ticket <= prior_win.end());
        assert(read.timestamp == cell.1@.0);
        let tracked obs = if ticket == prior_win.end() {
            assert(cell.0.get_timestamp(before).is_some());
            assert(cell.0.get_timestamp(before).unwrap() <= cell.1@.0);
            record_empty_unpublished(pub_inst, &mut journal.0, ticket, before)
        } else {
            assert(prior_win.rights.contains_key(ticket));
            assert(journal.1.contains_key(ticket));
            assert(prior_win.republished.is_none());
            let ghost msg = full.unwrap();
            assert(journal.1[ticket].1.0@.message == msg);
            if before.contains(msg.message) {
                cell.0.get_timestamp_monotonic(before, msg.message);
                assert(msg.stamp <= read.timestamp);
                assert(cell.1@.0 < msg.stamp);
                assert(false);
            }
            record_empty_published(pub_inst, &mut journal.0, journal.1.tracked_borrow(ticket), before)
        };
        (journal, None, Some(obs))
    };
    let tracked live = assemble(key, next, writer, parked, journal);
    (live, right, Ghost(receipt), claim, empty_obs)
}

/// Gives a claimed bounded front back into the shared invariant without mutating the slot word.
pub(in crate::queues) proof fn give_back_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, tracked right: R,
    tracked claim: ClaimedPublication<R, V>, was_republished: bool,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, live),
        old(reader).id() == key.reader,
        old(reader)@.claimed(), !old(reader)@.loaned(), !old(reader)@.parked,
        ({
            let ticket = old(reader)@.ticket - 1;
            let idx = key.index(ticket);
            let full = live.0.1.1.0@[idx].1;
            &&& (key.records)(idx, right, live.0.1.0[idx].0, full)
            &&& Some(claim.registry()) == key.registry
            &&& claim.record().ticket == ticket
            &&& claim.record().cell == key.window.cells[idx as int]
            &&& claim.ready(full.message)
            &&& if was_republished {
                &&& full.message.contains(claim.record().message.message)
                &&& (key.same_item)(claim.record().payload, right)
                &&& live.0.1.0[idx].0.get_timestamp(old(reader)@.seen) matches Some(s) && full.stamp <= s
            } else {
                claim.record().message == full && claim.record().payload == right
            }
        }),
    ensures
        LiveInterval::inv(key, out), out.1.0 == live.1.0, out.0.1.0 == live.0.1.0,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress {
            ticket: old(reader)@.ticket - 1, claim: None, republished: was_republished, ..old(reader)@
        }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let ghost prior_parts = live.0;
    let tracked (parts, (writer, (parked, journal))) = live;
    let tracked (window_parts, (cells, (Ghost(publication), ((mut authority, Ghost(loan)), vacant)))) = parts;
    authority.agree(reader);
    let ghost prior_reader = reader@;
    let ghost ticket = prior_reader.ticket - 1;
    let ghost idx = key.index(ticket);
    let tracked mut window = Window::unpack(window_parts, key.window);
    let ghost snapshot_win = window;
    assert(publication.contains_key(idx));
    assert(agrees_with_window(key, snapshot_win, cells, publication, idx));
    let ghost full = publication[idx].1;
    window.give_back_front(key.window, right, full.stamp, was_republished);
    authority.update(reader, super::ReaderProgress {
        ticket, claim: None, republished: was_republished, ..prior_reader
    });
    assert forall |i: usize| #[trigger] publication.contains_key(i) implies
        agrees_with_window(key, window, cells, publication, i) by {
        assert(agrees_with_window(key, snapshot_win, cells, publication, i));
        if i != idx {
            assert(publication[i].0 != ticket);
        }
    };
    assert forall |t: int| #[trigger] window.rights.contains_key(t) implies {
        publication.contains_key(key.index(t)) && publication[key.index(t)].0 == t
    } by {
        if t != ticket {
            assert(snapshot_win.rights.contains_key(t));
        }
    };
    let tracked next = pack_physical(key, window, cells, publication, authority, vacant, loan);
    let tracked journal = record_unclaimed(
        key, prior_parts, next, journal, key.registry.unwrap(), claim, ticket,
    );
    assemble(key, next, writer, parked, journal)
}

/// Clears the claimed bounded front word into the `taken` state while keeping its vacancy out for transfer.
pub(in crate::queues) proof fn take_front_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, prior: LiveParts<R, E, V>, tracked changed: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, clear: StoreData, start: ThreadView, after: ThreadView,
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
            &&& start.contains(before.hist().thread_view(old(reader)@.claim.unwrap().stamp))
            &&& store_relaxed(before, next, start, after, key.vacancy, clear.timestamp, clear.message_view)
            &&& sees_latest(next, after, clear.timestamp)
        }),
        start.contains(old(reader)@.seen), after.contains(start), clear.order == Ordering::Relaxed,
    ensures
        LiveInterval::inv(key, out), out.1 == prior.1,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { claim: None, taken: true, seen: after, ..old(reader)@ }),
        out.0.1.0 == prior.0.1.0.insert(key.index(old(reader)@.ticket - 1),
            (changed.0.1.0[key.index(old(reader)@.ticket - 1)].0, Ghost((clear.timestamp, after)))),
{
    live_parts_valid(key, prior);
    physical_parts_valid(key, prior.0);
    let tracked (parts, (writer, (parked, journal))) = changed;
    let tracked (window_parts, (mut cells, (Ghost(publication), ((mut authority, _), vacant)))) = parts;
    let tracked mut window = Window::unpack(window_parts, key.window);
    authority.agree(reader);
    let ghost snapshot = window;
    let ghost ticket = reader@.ticket - 1;
    let ghost index = key.index(ticket);
    let ghost previous = old(reader)@;
    let ghost prior_point = prior.0.1.0[index].0;
    let tracked (point, _) = cells.tracked_remove(index);
    assert(publication.contains_key(index) && publication[index].0 == ticket);
    assert(cell_valid(key, index, prior.0.1.0[index], current(publication, index), previous.seen));
    assert forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp) implies {
        let word = point.hist().value(stamp);
        word == key.vacancy || (key.payload)(word)
    } by {
        if stamp != clear.timestamp {
            assert(prior_point.hist().contains_timestamp(stamp));
            assert(point.hist().get(stamp) == prior_point.hist().get(stamp));
        }
    };
    let floor = prior.0.1.0[index].1@;
    clear_visible_front(
        prior_point, point, floor.0, key.vacancy, publication[index].1, floor.1, start, after, clear,
    );
    window.take_claimed(key.window, &point, prior_point, key.vacancy, clear, after);
    cells.tracked_insert(index, (point, Ghost((clear.timestamp, after))));
    let ghost remaining = publication.remove(index);
    authority.update(reader, super::ReaderProgress { claim: None, taken: true, seen: after, ..previous });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(remaining, i), after)
        &&& !remaining.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        if i != index {
            assert(prior.0.1.0[i] == cells[i]);
            assert(cell_valid(key, i, prior.0.1.0[i], current(publication, i), previous.seen));
            if !remaining.contains_key(i) {
                assert(!publication.contains_key(i));
                assert(vacancy_origin(key, snapshot, i, prior.0.1.0[i]));
            }
        }
    };
    assert forall |i: usize| #[trigger] remaining.contains_key(i) implies
        agrees_with_window(key, window, cells, remaining, i) by {
        assert(agrees_with_window(key, snapshot, prior.0.1.0, publication, i));
        assert(publication[i].0 != ticket && i != index && cells[i] == prior.0.1.0[i]);
    };
    assert forall |t: int| #[trigger] window.rights.contains_key(t) implies {
        &&& remaining.contains_key(key.index(t))
        &&& remaining[key.index(t)].0 == t
        &&& remaining[key.index(t)] == publication[key.index(t)]
    } by {
        assert(snapshot.rights.contains_key(t));
        assert(publication[key.index(t)].0 == t);
        assert(key.index(t) != index);
    };
    assert forall |i: usize| #[trigger] remaining.contains_key(i)
        implies writer@.seen.contains(remaining[i].1.message) || after.contains(remaining[i].1.message) by {
        assert(publication.contains_key(i));
        if !writer@.seen.contains(publication[i].1.message) {
            ThreadView::contains_trans(after, previous.seen, publication[i].1.message);
        }
    };
    window.head.word().get_timestamp_monotonic(after, previous.seen);
    assert forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) implies {
        let idx = key.index(t);
        &&& t <= window.end()
        &&& (t == window.end() ==> {
            let cell = all_cells(cells, None)[idx];
            cell.0.get_timestamp(v) matches Some(s) && s <= cell.1@.0
        })
    } by {
        if t == window.end() {
            let idx = key.index(t);
            let old_cell = all_cells(prior.0.1.0, None)[idx];
            let new_cell = all_cells(cells, None)[idx];
            assert(old_cell.0.get_timestamp(v) matches Some(s) && s <= old_cell.1@.0);
            new_cell.0.get_timestamp_loc(old_cell.0, v);
            if idx == index {
                assert(prior.0.1.0[index].1@.0 < clear.timestamp);
            }
        }
    };
    let tracked next = pack_physical(key, window, cells, remaining, authority, vacant, None);
    assemble(key, next, writer, parked, journal)
}

/// Retires a taken bounded front after the sink accepts the item, returning its vacancy to the invariant.
pub(in crate::queues) proof fn retire_taken_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, tracked emptied: E,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, live), old(reader).id() == key.reader,
        old(reader)@.taken, !old(reader)@.parked,
        (key.vacant)(key.index(old(reader)@.ticket - 1), emptied,
            live.0.1.0[key.index(old(reader)@.ticket - 1)].1@.1),
    ensures
        LiveInterval::inv(key, out), out.1 == live.1,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress { taken: false, ..old(reader)@ }),
        !final(reader)@.republished,
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (parked, journal))) = live;
    let tracked (window_parts, (cells, (Ghost(publication), ((mut authority, _), mut vacant)))) = parts;
    let tracked mut window = Window::unpack(window_parts, key.window);
    authority.agree(reader);
    let ghost snapshot = window;
    let ghost ticket = reader@.ticket - 1;
    let ghost index = key.index(ticket);
    let ghost previous = old(reader)@;
    if writer@.reserved {
        assert(snapshot.head_ticket() <= ticket < snapshot.end());
        distinct_slots(key, ticket, snapshot.end());
        assert(index != key.index(writer@.end));
    }
    assert(vacancy_origin(key, snapshot, index, cells[index]));
    window.retire_taken(key.window);
    let ghost prior_vacancies = vacant;
    vacant.tracked_insert(index, emptied);
    authority.update(reader, super::ReaderProgress { taken: false, ..previous });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication, i), previous.seen)
        &&& !publication.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        if !publication.contains_key(i) {
            assert(vacancy_origin(key, snapshot, i, cells[i]));
        }
    };
    assert forall |i: usize| #[trigger] publication.contains_key(i) implies
        super::agrees_with_window(key, window, cells, publication, i) by {
        assert(super::agrees_with_window(key, snapshot, cells, publication, i));
    };
    assert forall |i: usize| #[trigger] vacant.contains_key(i) implies
        (key.vacant)(i, vacant[i], if window.retired.contains_key(i as int) { cells[i].1@.1 } else { key.initial }) by {
        if i != index {
            assert(prior_vacancies.contains_key(i) && vacant[i] == prior_vacancies[i]);
            assert(snapshot.retired.contains_key(i as int) == window.retired.contains_key(i as int));
        }
    };
    assert(super::physical_valid(key, window, cells, publication, reader@, vacant));
    let tracked next = pack_physical(key, window, cells, publication, authority, vacant, None);
    assert(super::publications::active_matches(key, window, publication, journal, key.registry.unwrap()));
    assert(writer_matches(window, key.window.capacity, writer@));
    assemble(key, next, writer, parked, journal)
}

/// Republishes an item into a taken bounded front after sink refusal, rolling the reader back by one ticket.
pub(in crate::queues) proof fn republish_taken_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, prior: LiveParts<R, E, V>, tracked changed: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader, tracked right: R, tracked claim: ClaimedPublication<R, V>,
    word: V, release: StoreData, start: ThreadView, after: ThreadView,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, prior), old(reader).id() == key.reader,
        old(reader)@.taken, !old(reader)@.parked,
        old(reader)@.seen.contains(claim.record().message.message),
        claim.ready(start),
        prior.0.1.1.1.0.0@ == old(reader)@,
        changed.1 == prior.1, changed.0.1.1.1.0.1 == prior.0.1.1.1.0.1, changed.0.0 == prior.0.0, changed.0.1.1 == prior.0.1.1,
        start.contains(old(reader)@.seen), after.contains(start),
        release.order == Ordering::Release, (key.payload)(word), word != key.vacancy,
        ({
            let ticket = old(reader)@.ticket - 1;
            let i = key.index(ticket);
            let before = prior.0.1.0[i].0;
            let next = changed.0.1.0[i].0;
            &&& changed.0.1.0 == prior.0.1.0.insert(i, (next, prior.0.1.0[i].1))
            &&& store_release(before, next, start, after, word, release.timestamp, release.message_view)
            &&& (key.records)(i, right, next, FrontMessage { stamp: release.timestamp, word, message: release.message_view })
            &&& Some(claim.registry()) == key.registry
            &&& claim.record().ticket == ticket
            &&& claim.record().cell == key.window.cells[i as int]
            &&& (key.same_item)(claim.record().payload, right)
        }),
    ensures
        LiveInterval::inv(key, out), out.1.0 == prior.1.0,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress {
            ticket: old(reader)@.ticket - 1, taken: false, republished: true, seen: after, ..old(reader)@
        }),
{
    claim.ready_later(start, after);
    ThreadView::contains_trans(after, start, old(reader)@.seen);
    ThreadView::contains_trans(after, old(reader)@.seen, claim.record().message.message);
    live_parts_valid(key, prior);
    physical_parts_valid(key, prior.0);
    let tracked (parts, (writer, (parked, journal))) = changed;
    let tracked (window_parts, (cells, (Ghost(publication), ((mut authority, _), vacant)))) = parts;
    let tracked mut window = Window::unpack(window_parts, key.window);
    authority.agree(reader);
    let ghost snapshot_win = window;
    let ghost ticket = reader@.ticket - 1;
    let ghost index = key.index(ticket);
    let ghost previous = old(reader)@;
    let ghost prior_point = prior.0.1.0[index].0;
    let ghost empty = prior.0.1.0[index].1;
    let ghost point = cells[index].0;
    let ghost msg = FrontMessage { stamp: release.timestamp, word, message: release.message_view };
    assert(cell_valid(key, index, prior.0.1.0[index], None, previous.seen));
    prior_point.get_timestamp_monotonic(start, empty@.1);
    assert(sees_latest(prior_point, start, empty@.0));
    published_latest(prior_point, point, start, after, word, empty@.0, release);
    prior_point.preserves_prefix(point, empty@.0, empty@.1, word, release.timestamp, release.message_view);
    record_publication(prior_point, point, empty@.0, key.vacancy, msg);
    assert forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp) implies {
        let v = point.hist().value(stamp);
        v == key.vacancy || (key.payload)(v)
    } by {
        if stamp != release.timestamp {
            assert(prior_point.hist().contains_timestamp(stamp));
            assert(point.hist().get(stamp) == prior_point.hist().get(stamp));
        }
    };
    window.republish_taken(key.window, right, &cells.tracked_borrow(index).0, prior_point, word, release);
    let ghost updated = publication.insert(index, (ticket, msg));
    authority.update(reader, super::ReaderProgress {
        ticket, taken: false, republished: true, seen: after, ..previous
    });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(updated, i), after)
        &&& !updated.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        if i != index {
            assert(cells[i] == prior.0.1.0[i]);
            assert(cell_valid(key, i, prior.0.1.0[i], current(publication, i), previous.seen));
            if !updated.contains_key(i) {
                assert(!publication.contains_key(i));
                assert(vacancy_origin(key, snapshot_win, i, prior.0.1.0[i]));
            }
        }
    };
    assert forall |j: int| #[trigger] window.retired.contains_key(j) implies
        after.contains(window.retired[j]@.seen) by {
        assert(snapshot_win.retired.contains_key(j));
        ThreadView::contains_trans(after, previous.seen, window.retired[j]@.seen);
    };
    assert forall |i: usize| #[trigger] updated.contains_key(i) implies
        agrees_with_window(key, window, cells, updated, i) by {
        if i != index {
            assert(publication.contains_key(i));
            assert(agrees_with_window(key, snapshot_win, prior.0.1.0, publication, i));
            assert(publication[i].0 != ticket && cells[i] == prior.0.1.0[i]);
        }
    };
    assert forall |t: int| #[trigger] window.rights.contains_key(t) implies {
        updated.contains_key(key.index(t)) && updated[key.index(t)].0 == t
    } by {
        if t != ticket {
            assert(snapshot_win.rights.contains_key(t));
            distinct_slots(key, ticket, t);
            assert(key.index(t) != index);
        }
    };
    assert forall |i: usize| #[trigger] updated.contains_key(i)
        implies writer@.seen.contains(updated[i].1.message) || after.contains(updated[i].1.message) by {
        if i != index {
            assert(publication.contains_key(i));
            if !writer@.seen.contains(publication[i].1.message) {
                ThreadView::contains_trans(after, previous.seen, publication[i].1.message);
            }
        }
    };
    window.head.word().get_timestamp_monotonic(after, previous.seen);
    assert forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) implies {
        let idx = key.index(t);
        &&& t <= window.end()
        &&& (t == window.end() ==> {
            let cell = all_cells(cells, None)[idx];
            cell.0.get_timestamp(v) matches Some(s) && s <= cell.1@.0
        })
    } by {
        if t == window.end() {
            let idx = key.index(t);
            let old_cell = all_cells(prior.0.1.0, None)[idx];
            let new_cell = all_cells(cells, None)[idx];
            assert(old_cell.0.get_timestamp(v) matches Some(s) && s <= old_cell.1@.0);
            new_cell.0.get_timestamp_loc(old_cell.0, v);
        }
    };
    let tracked next = pack_physical(key, window, cells, updated, authority, vacant, None);
    assert forall |other: int| #[trigger] snapshot_win.rights.contains_key(other) implies
        next.1.1.0@[key.index(other)] == prior.0.1.1.0@[key.index(other)] by {
        distinct_slots(key, ticket, other);
    };
    let tracked journal = record_unclaimed(
        key, prior.0, next, journal, key.registry.unwrap(), claim, ticket,
    );
    assemble(key, next, writer, parked, journal)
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
            &&& start.contains(before.hist().thread_view(old(reader)@.claim.unwrap().stamp))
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
    assert forall |j: usize| #[trigger] next.1.1.0@.contains_key(j)
        implies writer@.seen.contains(next.1.1.0@[j].1.message)
            || after.contains(next.1.1.0@[j].1.message) by {
        assert(prior.0.1.1.0@.contains_key(j));
        if !writer@.seen.contains(next.1.1.0@[j].1.message) {
            ThreadView::contains_trans(after, old(reader)@.seen, next.1.1.0@[j].1.message);
        }
    };
    assert forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) implies {
        let idx = key.index(t);
        &&& t <= Window::from_parts(next.0).end()
        &&& (t == Window::from_parts(next.0).end() ==> {
            let cell = all_cells(next.1.0, next.1.1.1.0.1@)[idx];
            cell.0.get_timestamp(v) matches Some(s) && s <= cell.1@.0
        })
    } by {
        if t == Window::from_parts(next.0).end() {
            let idx = key.index(t);
            let old_cell = all_cells(prior.0.1.0, prior.0.1.1.1.0.1@)[idx];
            let new_cell = all_cells(next.1.0, next.1.1.1.0.1@)[idx];
            assert(old_cell.0.get_timestamp(v) matches Some(s) && s <= old_cell.1@.0);
            new_cell.0.get_timestamp_loc(old_cell.0, v);
            if idx == i {
                assert(prior.0.1.0[i].1@.0 < clear.timestamp);
            }
        }
    };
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
    assert forall |j: usize| #[trigger] next.1.1.0@.contains_key(j)
        implies writer@.seen.contains(next.1.1.0@[j].1.message)
            || seen@.contains(next.1.1.0@[j].1.message) by {
        if !writer@.seen.contains(next.1.1.0@[j].1.message) {
            ThreadView::contains_trans(seen@, old(reader)@.seen, next.1.1.0@[j].1.message);
        }
    };
    assemble(key, next, writer, parked, journal)
}


/// Parks the original unclaimed consumer fragment in an opened protocol.
///
/// The receipt records the parked reader and the progress it was parked with, and agrees
/// with the protocol's parking custody until `unpark_reader` consumes it.
pub(in crate::queues) proof fn park_reader<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>, tracked mut reader: PhysicalReader,
) -> (tracked out: (LiveParts<R, E, V>, ParkedReceipt))
    requires LiveInterval::inv(key, live), reader.id() == key.reader, !reader@.claimed(), !reader@.taken, !reader@.parked, !reader@.front_parked,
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

/// Parks a claimed bounded front into `BoundedFrontPark` (namespace 24), leaving `reader` at published head.
pub(in crate::queues) proof fn park_front_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked front_auth: &mut GhostVarAuth<Option<(ThreadView, (int, super::FrontClaim))>>,
    view: ThreadView,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, live),
        old(reader).id() == key.reader,
        old(reader)@.claimed(),
        !old(reader)@.loaned(),
        !old(reader)@.taken,
        !old(reader)@.parked,
        !old(reader)@.front_parked,
        old(reader)@.ticket == old(reader)@.published + 1,
        old(front_auth).id() == key.front_park,
        view.contains(old(reader)@.seen),
    ensures
        LiveInterval::inv(key, out),
        old(front_auth)@.is_none(),
        final(front_auth).id() == old(front_auth).id(),
        final(front_auth)@ == Some((view, (old(reader)@.published, old(reader)@.claim.unwrap()))),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress {
            ticket: old(reader)@.published,
            claim: None,
            front_parked: true,
            seen: view,
            ..old(reader)@
        }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (slot, journal))) = live;
    let tracked (words, (cells, (Ghost(publication), ((mut authority, Ghost(loan)), vacant)))) = parts;
    authority.agree(reader);
    let ghost prior_r = reader@;
    let tracked mut window = Window::unpack(words, key.window);
    let ghost snapshot_win = window;
    assert(window.cleared == 0);
    let ghost fc = prior_r.claim.unwrap();
    window.park_claimed_front(key.window);
    let tracked slot = parked_update_front(slot, front_auth, Some((view, (prior_r.published, fc))));
    authority.update(reader, super::ReaderProgress {
        ticket: prior_r.published,
        claim: None,
        front_parked: true,
        seen: view,
        ..prior_r
    });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication, i), view)
        &&& !publication.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        assert(cell_valid(key, i, cells[i], current(publication, i), prior_r.seen));
        if !publication.contains_key(i) {
            assert(vacancy_origin(key, snapshot_win, i, cells[i]));
        }
    };
    assert forall |i: int| #[trigger] window.retired.contains_key(i) implies
        view.contains(window.retired[i]@.seen) by {
        ThreadView::contains_trans(view, prior_r.seen, window.retired[i]@.seen);
    };
    assert forall |i: usize| #[trigger] publication.contains_key(i) implies
        agrees_with_window(key, window, cells, publication, i) by {
        assert(agrees_with_window(key, snapshot_win, cells, publication, i));
    };
    assert forall |i: usize| #[trigger] publication.contains_key(i)
        implies writer@.seen.contains(publication[i].1.message)
            || view.contains(publication[i].1.message) by {
        if !writer@.seen.contains(publication[i].1.message) {
            ThreadView::contains_trans(view, prior_r.seen, publication[i].1.message);
        }
    };
    window.head.word().get_timestamp_monotonic(view, prior_r.seen);
    let tracked next = pack_physical(key, window, cells, publication, authority, vacant, loan);
    assemble(key, next, writer, slot, journal)
}

/// Unparks a previously parked bounded front from `BoundedFrontPark` (namespace 24).
pub(in crate::queues) proof fn unpark_front_live_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked front_auth: &mut GhostVarAuth<Option<(ThreadView, (int, super::FrontClaim))>>,
    view: ThreadView,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, live),
        old(reader).id() == key.reader,
        old(reader)@.front_parked,
        old(reader)@.at_published_head(),
        !old(reader)@.parked,
        old(front_auth).id() == key.front_park,
        view.contains(old(reader)@.seen),
    ensures
        LiveInterval::inv(key, out),
        old(front_auth)@ matches Some((pv, (t, fc))) && view.contains(pv) && t == old(reader)@.published,
        final(front_auth).id() == old(front_auth).id(),
        final(front_auth)@.is_none(),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::ReaderProgress {
            ticket: old(reader)@.published + 1,
            claim: Some(old(front_auth)@.unwrap().1.1),
            front_parked: false,
            seen: view,
            ..old(reader)@
        }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (writer, (slot, journal))) = live;
    let tracked (words, (cells, (Ghost(publication), ((mut authority, Ghost(loan)), vacant)))) = parts;
    authority.agree(reader);
    let ghost prior_r = reader@;
    let tracked mut window = Window::unpack(words, key.window);
    let ghost snapshot_win = window;
    let ghost token_val = parked_front_token(slot).unwrap();
    let ghost pv = token_val.0;
    let ghost fc = token_val.1.1;
    ThreadView::contains_trans(view, prior_r.seen, pv);
    window.unpark_claimed_front(key.window);
    let tracked slot = parked_update_front(slot, front_auth, None);
    authority.update(reader, super::ReaderProgress {
        ticket: prior_r.published + 1,
        claim: Some(fc),
        front_parked: false,
        seen: view,
        ..prior_r
    });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication, i), view)
        &&& !publication.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        assert(cell_valid(key, i, cells[i], current(publication, i), prior_r.seen));
        if !publication.contains_key(i) {
            assert(vacancy_origin(key, snapshot_win, i, cells[i]));
        }
    };
    assert forall |i: int| #[trigger] window.retired.contains_key(i) implies
        view.contains(window.retired[i]@.seen) by {
        ThreadView::contains_trans(view, prior_r.seen, window.retired[i]@.seen);
    };
    assert forall |i: usize| #[trigger] publication.contains_key(i) implies
        agrees_with_window(key, window, cells, publication, i) by {
        assert(agrees_with_window(key, snapshot_win, cells, publication, i));
    };
    assert forall |i: usize| #[trigger] publication.contains_key(i)
        implies writer@.seen.contains(publication[i].1.message)
            || view.contains(publication[i].1.message) by {
        if !writer@.seen.contains(publication[i].1.message) {
            ThreadView::contains_trans(view, prior_r.seen, publication[i].1.message);
        }
    };
    window.head.word().get_timestamp_monotonic(view, prior_r.seen);
    let tracked next = pack_physical(key, window, cells, publication, authority, vacant, loan);
    assemble(key, next, writer, slot, journal)
}

} // verus!
