// verus: proven
//! Growing single-consumer slot transitions, LINK handoff, head commit, and cursor parking.

use super::handoff::HandoffMeta;
use super::{
    GrowingReaderMeta, GrowingReaderToken, GrowingSpscKey, GrowingSpscParts, growing_life_valid,
    growing_spsc_valid, growing_writer_valid, handoff_meta_matches, life_of,
};
use crate::queues::sp_access::verus::{HeadFloor, HeadRight};
use crate::queues::verus::bounded_physical::{FrontClaim, PhysicalReader, ReaderProgress};
use crate::queues::verus::bounded_reuse_view::{
    SlotRetirement, covers_head_message, head_carries, retain_acquired_head,
};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_physical::life::{
    Handoff, Hold, Life, PosState, Reader, seen_at,
};
use crate::queues::verus::growing_physical::parts::LifeParts;
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use crate::queues::verus::publication_registry::{
    ClaimedPublication, EmptyObservation, Publication, PublicationInstance, claim_publication,
    claim_publication_item, record_empty_published, record_empty_unpublished, registry_empties,
    stored_matches, stored_matches_item, unclaim_publication,
};
use crate::queues::verus::sp_credit::{represents, sees_latest};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
    store_release,
};
use euhedral_weak_memory::thread_view::{Objective, ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// Marks the growing consumer cursor (and optional parked front claim) checked out inside `GrowingSpscParts`.
pub(in crate::queues) proof fn growing_unpark_consumer<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked park_auth: &mut GhostVarAuth<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    view: ThreadView,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        !old(reader)@.loaned(),
        old(park_auth).id() == key.consumer_park,
        view.contains(old(reader)@.seen),
    ensures
        growing_spsc_valid(key, out),
        old(park_auth)@ matches Some((pv, parked_claim)) && view.contains(pv)
            && (parked_claim.is_some() == old(reader)@.front_parked)
            && (parked_claim matches Some((t, _)) ==> t == old(reader)@.published),
        final(park_auth).id() == old(park_auth).id(),
        final(park_auth)@.is_none(),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published + (if old(park_auth)@.unwrap().1.is_some() { 1int } else { 0int }),
            claim: match old(park_auth)@.unwrap().1 { Some((_, fc)) => Some(fc), None => None },
            loan_floor: Some((0, view)),
            front_parked: false,
            seen: view,
            ..old(reader)@
        }),
{
    let ghost before_parts = parts;
    parts.reader.agree(reader);
    park_auth.agree(&parts.consumer_park_token);
    let ghost prior_r = reader@;
    let ghost rgen = parts.reader_meta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost rl = life_of(parts, rgen);
    let ghost (pv, parked_claim) = park_auth@.unwrap();
    let ghost fc_opt = match parked_claim { Some((_, fc)) => Some(fc), None => None };
    ThreadView::contains_trans(view, prior_r.seen, pv);
    ThreadView::contains_trans(view, prior_r.seen, rl.floor);
    ThreadView::contains_trans(view, prior_r.seen, parts.reader_meta@.last_head.seen);
    parts.head.word().get_timestamp_monotonic(view, prior_r.seen);
    if let Some(ft) = parts.front_republished {
        let ghost fidx = rl.key.index(ft);
        rl.all_points()[fidx].get_timestamp_monotonic(view, prior_r.seen);
    }
    park_auth.update(&mut parts.consumer_park_token, None);
    parts.reader.update(reader, ReaderProgress {
        ticket: prior_r.published + (if parked_claim.is_some() { 1int } else { 0int }),
        claim: fc_opt,
        loan_floor: Some((0, view)),
        front_parked: false,
        seen: view,
        ..prior_r
    });
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Marks the growing consumer cursor (and optional claimed front) parked back into `ConsumerParkInvariant`.
pub(in crate::queues) proof fn growing_park_consumer<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked park_auth: &mut GhostVarAuth<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    view: ThreadView,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.taken,
        old(reader)@.ticket == old(reader)@.published + (if old(reader)@.claimed() { 1int } else { 0int }),
        old(park_auth).id() == key.consumer_park,
        view.contains(old(reader)@.seen),
    ensures
        growing_spsc_valid(key, out),
        old(park_auth)@.is_none(),
        final(park_auth).id() == old(park_auth).id(),
        final(park_auth)@ == Some((
            view,
            match old(reader)@.claim {
                Some(fc) => Some((old(reader)@.published, fc)),
                None => None,
            },
        )),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published,
            claim: None,
            loan_floor: None,
            front_parked: old(reader)@.claimed(),
            seen: view,
            ..old(reader)@
        }),
        final(reader)@.at_published_head(),
{
    let ghost before_parts = parts;
    parts.reader.agree(reader);
    park_auth.agree(&parts.consumer_park_token);
    let ghost prior_r = reader@;
    let ghost rgen = parts.reader_meta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost rl = life_of(parts, rgen);
    assert(growing_life_valid(key, parts, rgen));
    assert(rl.loaned_word.is_none());
    ThreadView::contains_trans(view, prior_r.seen, rl.floor);
    ThreadView::contains_trans(view, prior_r.seen, parts.reader_meta@.last_head.seen);
    parts.head.word().get_timestamp_monotonic(view, prior_r.seen);
    if let Some(ft) = parts.front_republished {
        let ghost fidx = rl.key.index(ft);
        rl.all_points()[fidx].get_timestamp_monotonic(view, prior_r.seen);
    }
    let ghost parked_claim = match prior_r.claim {
        Some(fc) => Some((prior_r.published, fc)),
        None => None,
    };
    park_auth.update(&mut parts.consumer_park_token, Some((view, parked_claim)));
    parts.reader.update(reader, ReaderProgress {
        ticket: prior_r.published,
        claim: None,
        loan_floor: None,
        front_parked: prior_r.claim.is_some(),
        seen: view,
        ..prior_r
    });
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, before_parts, g, before_parts.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, before_parts, g));
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Unpacks the active consumer generation's `Life` and proves the front slot word is present.
pub(in crate::queues) proof fn growing_open_front_life<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked reader: &PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
) -> (tracked out: (
    GrowingSpscParts<R, E, V>,
    Life<Option<R>, E, V>,
    GhostVar<Reader<Option<R>, E>>,
    Ghost<LifeParts<Option<R>, E, V>>,
    Ghost<Life<Option<R>, E, V>>,
))
    requires
        growing_spsc_valid(key, parts),
        reader.id() == key.reader,
        rmeta.id() == key.reader_meta,
        instance == rmeta@.instance,
        reader@.loaned(),
    ensures
        !out.0.lives.contains_key(rmeta@.generation),
        Life::from_parts(out.3@) == out.4@,
        out.1 == out.4@,
        out.1.valid(),
        out.1.key == rmeta@.life_key,
        out.1.key.empty == key.vacancy,
        out.1.key.full == key.payload,
        out.1.key.link == key.link,
        out.1.instance == instance,
        out.2.id() == out.1.key.reader,
        out.2@ == out.1.reader@,
        out.1.consumed == reader@.ticket - (if out.1.hold() is Free { 0int } else { 1int }),
        (out.1.hold() is Loaned) == reader@.claimed(),
        (out.1.hold() is Taken) == reader@.taken,
        (out.1.hold() is Free) == (!reader@.claimed() && !reader@.taken),
        out.1.loaned_word.is_some() <==> (reader@.loan_floor matches Some((tag, _)) && tag == 2),
        reader@.claimed() && out.1.loaned_word.is_none() ==> (
            out.1.points.contains_key(out.1.key.index(out.1.consumed))
            && (key.claim_history)(out.1.points[out.1.key.index(out.1.consumed)]) == reader@.claim.unwrap().history
        ),
        out.1.frozen matches Some(fr) ==> out.1.key.first < fr,
        reader@.seen.contains(out.1.floor),
        growing_spsc_valid(key, GrowingSpscParts {
            lives: out.0.lives.insert(
                rmeta@.generation,
                (out.3@, (Ghost((instance, rmeta@.share_id, rmeta@.marker_claim)), out.2)),
            ),
            ..out.0
        }),
        parts == (GrowingSpscParts {
            lives: out.0.lives.insert(
                rmeta@.generation,
                (out.3@, (Ghost((instance, rmeta@.share_id, rmeta@.marker_claim)), out.2)),
            ),
            ..out.0
        }),
{
    let ghost orig_parts = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    assert(growing_life_valid(key, parts, rgen));
    if rgen == wgen && life_of(parts, rgen).frozen.is_some() {
        let ghost wl = life_of(parts, rgen);
        assert(growing_writer_valid(key, parts));
        assert(key.window_size() >= 2);
        assert(wl.frozen == Some(parts.writer@.end));
        if parts.writer_meta@.entered {
            assert(2 * wl.key.first <= parts.writer@.floor.position);
            assert(parts.writer@.tickets.positions().epoch == parts.writer@.floor.position + key.window_size());
        } else {
            assert(parts.writer@.tickets.positions().epoch == 2 * wl.key.first + key.window_size());
        }
        assert(wl.key.first < wl.frozen.unwrap());
    }
    let tracked (rl_parts, (rl_ids, rl_reader)) = parts.lives.tracked_remove(rgen);
    let ghost before_rl_parts = rl_parts;
    let tracked rl = Life::unpack(rl_parts, instance);
    let ghost before_rl = rl;
    let ghost rebuilt = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    assert(rl_ids@ == (instance, rmeta@.share_id, rmeta@.marker_claim));
    assert(rebuilt.lives =~= orig_parts.lives);
    assert(rebuilt == orig_parts);
    (parts, rl, rl_reader, Ghost(before_rl_parts), Ghost(before_rl))
}

/// Classifies an Acquire load on the active consumer generation's front slot word.
pub(in crate::queues) proof fn growing_classify_front_acquire<R: Objective, E: Objective, V>(
    rl: &Life<Option<R>, E, V>,
    start: ThreadView,
    after: ThreadView,
    observed: V,
    load: LoadData,
)
    requires
        rl.valid(),
        rl.loaned_word.is_none(),
        !(rl.hold() is Taken),
        start.contains(rl.floor),
        load.order == Ordering::Acquire,
        load_acquire(
            rl.points[rl.key.index(rl.consumed)],
            start, after, observed, load.timestamp, load.message_view,
        ),
    ensures
        observed == rl.key.empty || (rl.key.full)(observed) || observed == rl.key.link,
        observed == rl.key.link ==> {
            &&& rl.hold() is Free
            &&& rl.frozen == Some(rl.consumed)
            &&& rl.state(rl.consumed) is Linked
        },
        rl.hold() is Loaned ==> {
            &&& (rl.key.full)(observed)
            &&& rl.message(rl.consumed) matches Some(msg)
            &&& load.timestamp == msg.stamp
            &&& observed == msg.word
            &&& load.message_view == msg.message
        },
        observed == rl.key.empty ==> load.timestamp == rl.empties[rl.key.index(rl.consumed)],
        (rl.key.full)(observed) ==> rl.messages[rl.key.index(rl.consumed)] == rl.message(rl.consumed),
{
    let ghost t = rl.consumed;
    let ghost idx = rl.key.index(t);
    rl.key.index_is_mod(t);
    rl.slot_words(idx);
    let ghost point = rl.points[idx];
    point.get_timestamp_monotonic(start, rl.floor);
    crate::queues::verus::front_history::classify_acquire(
        point, start, after, rl.empties[idx], rl.key.empty, rl.messages[idx], observed, load,
    );
    if load.timestamp == rl.empties[idx] {
        assert(observed == rl.key.empty);
        if rl.hold() is Loaned {
            assert(rl.marks.contains_key(t) && rl.state(t) is Loaned);
            assert(rl.message(t) is Some);
            let ghost msg = rl.message(t).unwrap();
            assert(crate::queues::verus::growing_physical::life::seen_at(point, rl.floor, msg.stamp));
            point.get_timestamp_monotonic(start, rl.floor);
            assert(msg.stamp <= load.timestamp);
            assert(rl.empties[idx] < msg.stamp);
            assert(false);
        }
    } else {
        assert(rl.messages[idx] is Some);
        let ghost msg = rl.messages[idx].unwrap();
        assert(load.timestamp == msg.stamp && observed == msg.word);
        assert(!rl.vacant.contains_key(idx));
        assert(rl.occupied(idx));
        let ghost q = choose|q: int| rl.live(q) && #[trigger] rl.key.index(q) == idx;
        rl.key.same_slot_same_position(q, t);
        assert(q == t);
        assert(rl.marks.contains_key(t));
        assert(rl.message(t) == rl.messages[idx]);
        assert(rl.marks.contains_key(t) && rl.live(t) && rl.state(t).has_message());
        if rl.state(t) is Linked {
            assert(observed == rl.key.link);
            assert(rl.frozen == Some(t));
            assert(rl.hold() is Free);
        } else {
            assert((rl.key.full)(observed));
        }
    }
}

/// Closes an unmodified consumer front `Life` back into `GrowingSpscParts` after a repeat Acquire
/// while the front is already claimed (`Loaned`).
pub(in crate::queues) proof fn growing_reobserve_front<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked rl: Life<Option<R>, E, V>,
    tracked rl_reader: GhostVar<Reader<Option<R>, E>>,
    before_rl_parts: LifeParts<Option<R>, E, V>,
    tracked reader: &PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        reader.id() == key.reader,
        rmeta.id() == key.reader_meta,
        reader@.loan_floor matches Some((tag, _)) && tag == 0,
        reader@.claimed(),
        !parts.lives.contains_key(rmeta@.generation),
        Life::from_parts(before_rl_parts) == rl,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                rmeta@.generation,
                (before_rl_parts, (Ghost((rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
    ensures
        growing_spsc_valid(key, out),
        (key.claim_history)(rl.points[rl.key.index(rl.consumed)]) == reader@.claim.unwrap().history,
        rl.hold() is Loaned,
        rl.loaned_word.is_none(),
        rl.consumed == reader@.ticket - 1,
{
    let ghost rgen = rmeta@.generation;
    let ghost orig = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    assert(growing_life_valid(key, orig, rgen));
    let ghost idx = rl.key.index(rl.consumed);
    rl.key.index_is_mod(rl.consumed);
    rl.slot_words(idx);
    assert(rl.hold() is Loaned);
    assert(rl.loaned_word.is_none());
    assert(rl.all_points()[idx] == rl.points[idx]);
    assert((key.claim_history)(rl.points[idx]) == reader@.claim.unwrap().history);
    let ghost inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((inst, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    assert(life_of(parts, rgen) == rl);
    assert(parts.lives[rgen].1 == orig.lives[rgen].1);
    let ghost wgen = parts.writer_meta@.generation;
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert(life_of(parts, g) == life_of(orig, g));
        assert(life_of(parts, (g + 1) as nat) == life_of(orig, (g + 1) as nat));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.lives.contains_key(g));
        assert(parts.lives[g].1 == orig.lives[g].1);
        assert(life_of(parts, g) == life_of(orig, g));
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.journal == orig.journal);
        assert(parts.head == orig.head);
        assert(parts.writer == orig.writer);
        assert(parts.front_republished == orig.front_republished);
        assert(parts.reader_meta == orig.reader_meta);
        assert(parts.writer_meta == orig.writer_meta);
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat) == life_of(orig, (g + 1) as nat));
        }
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Closes an unmodified consumer front `Life` back into `GrowingSpscParts` after an empty Acquire,
/// recording the authenticated empty-front witness for `reader@.ticket` at `start`.
pub(in crate::queues) proof fn growing_poll_empty<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked rl: Life<Option<R>, E, V>,
    tracked rl_reader: GhostVar<Reader<Option<R>, E>>,
    before_rl_parts: LifeParts<Option<R>, E, V>,
    tracked pub_inst: &PublicationInstance,
    tracked reader: &PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
    load: LoadData,
    start: ThreadView,
    after: ThreadView,
    observed: V,
) -> (tracked out: (GrowingSpscParts<R, E, V>, EmptyObservation))
    requires
        key.registry == Some(pub_inst.id()),
        reader.id() == key.reader,
        rmeta.id() == key.reader_meta,
        reader@.loaned(),
        !reader@.claimed(), !reader@.taken,
        !parts.lives.contains_key(rmeta@.generation),
        Life::from_parts(before_rl_parts) == rl,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                rmeta@.generation,
                (before_rl_parts, (Ghost((rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        start.contains(reader@.seen),
        load.order == Ordering::Acquire,
        observed == key.vacancy,
        load_acquire(rl.points[rl.key.index(reader@.ticket)], start, after, observed,
            load.timestamp, load.message_view),
    ensures
        growing_spsc_valid(key, out.0),
        !reader@.republished,
        out.1.registry() == pub_inst.id(),
        out.1.ticket() == reader@.ticket,
        out.1.observed_from() == start,
{
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost orig = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost t = reader@.ticket;
    assert(growing_life_valid(key, orig, rgen));
    let ghost idx = rl.key.index(t);
    rl.key.index_is_mod(t);
    assert(rl.hold() is Free);
    assert(rl.loaned_word.is_none());
    assert(rl.consumed == t);
    ThreadView::contains_trans(start, reader@.seen, rl.floor);
    rl.poll_empty(&rl_reader, load, start, after, observed);
    rl.slot_words(idx);
    let ghost point = rl.points[idx];
    growing_classify_front_acquire(&rl, start, after, observed, load);
    assert(load.timestamp == rl.empties[idx]);
    // A republished front already has `seen_at(point, reader@.seen, msg.stamp)` with `msg.stamp > empties[idx]`.
    if reader@.republished {
        assert(orig.front_republished == Some(t));
        let ghost msg = rl.messages[idx].unwrap();
        assert(rl.all_points()[idx] == point);
        point.get_timestamp_monotonic(start, reader@.seen);
        assert(msg.stamp <= load.timestamp);
        assert(rl.empties[idx] < msg.stamp);
        assert(false);
    }
    assert(orig.front_republished.is_none());
    super::chain_first_monotone(key, orig, rgen, wgen);
    assert(growing_writer_valid(key, orig));
    assert(t <= parts.writer@.end) by {
        if rgen == wgen {
            let wl = life_of(orig, wgen);
            assert(wl == rl);
            if !orig.writer@.reserved {
                assert(wl.end == orig.writer@.end);
            } else if !orig.writer_meta@.growing {
                assert(wl.end == orig.writer@.end + 1);
                assert(wl.state(orig.writer@.end) is Claimed);
                assert(!(wl.state(orig.writer@.end) is Retired));
            } else if wl.frozen.is_some() {
                assert(wl.frozen == Some(orig.writer@.end));
            } else {
                assert(wl.consumed == orig.writer@.end);
            }
        } else {
            assert(rl.consumed <= life_of(orig, wgen).key.first);
            assert(2 * life_of(orig, wgen).key.first <= orig.writer@.tickets.positions().tail);
            assert(orig.writer@.end == orig.writer@.tickets.positions().tail / 2 + orig.released);
        }
    };
    let tracked (mut reg_auth, pending) = parts.journal;
    let tracked empty_obs = if t == parts.writer@.end {
        if rgen == wgen {
            point.get_timestamp_monotonic(start, rl.floor);
            assert(point.get_timestamp(start).is_some());
            assert(point.get_timestamp(start).unwrap() <= rl.empties[idx]);
        } else {
            assert(rgen < wgen);
            let ghost ngen = (rgen + 1) as nat;
            super::chain_first_monotone(key, orig, ngen, wgen);
            assert(rl.frozen == Some(life_of(orig, ngen).key.first));
            assert(t == rl.frozen.unwrap());
            assert(rl.state(t) is Linked);
            assert(handoff_meta_matches(key, orig, rgen, orig.handoff_meta@[rgen]));
            let ghost rmeta_ho = orig.handoff_meta@[rgen];
            let ghost rmsg = rl.messages[idx].unwrap();
            assert(rmsg.stamp == rmeta_ho.link_stamp && rmsg.message == rmeta_ho.link_view);
            assert(rl.empties[idx] < rmsg.stamp);
            if start.contains(rmeta_ho.link_view) {
                point.get_timestamp_monotonic(start, rmeta_ho.link_view);
                assert(rmsg.stamp <= load.timestamp);
                assert(false);
            }
            super::chain_link_views_monotone(key, orig, rgen, (wgen - 1) as nat);
            let ghost last_lv = orig.handoff_meta@[(wgen - 1) as nat].link_view;
            assert(parts.writer_meta@.prev_link_view == Some(last_lv));
            if start.contains(last_lv) {
                ThreadView::contains_trans(start, last_lv, rmeta_ho.link_view);
                assert(false);
            }
        }
        record_empty_unpublished(pub_inst, &mut reg_auth, t, start)
    } else {
        assert(t < parts.writer@.end);
        if rgen == wgen || t < rl.frozen.unwrap() {
            assert(t < rl.end) by {
                if rgen == wgen {
                    assert(t < orig.writer@.end <= rl.end);
                } else {
                    assert(t < rl.frozen.unwrap() < rl.end);
                }
            };
            assert(rl.live(t));
            assert(rl.state(t) is Published) by {
                assert(rl.rights_valid());
                assert(rl.marks.contains_key(t));
                assert(rl.links_consistent());
                assert(!(rl.state(t) is Retired));
                assert(!(rl.state(t) is Loaned));
                assert(!(rl.state(t) is Taken));
                if rgen == wgen {
                    assert(rl.frozen matches Some(fr) ==> fr == orig.writer@.end);
                    assert(rl.frozen matches Some(fr) ==> t != fr);
                    assert(!rl.state(t).at_link());
                    assert(!(rl.state(t) is Claimed));
                    assert(!(rl.state(t) is Freezing));
                    assert(!(rl.state(t) is Linked));
                } else {
                    assert(rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
                    assert(t != rl.frozen.unwrap());
                    assert(!rl.state(t).at_link());
                    assert(!(rl.state(t) is Claimed));
                }
            };
            assert(rl.records.contains_key(t));
            assert(pending.contains_key(t));
            let ghost msg = rl.message(t).unwrap();
            assert(rl.messages[idx] == Some(msg));
            assert(pending[t].1.0@.message == msg);
            if start.contains(msg.message) {
                point.get_timestamp_monotonic(start, msg.message);
                assert(msg.stamp <= load.timestamp);
                assert(rl.empties[idx] < msg.stamp);
                assert(false);
            }
            record_empty_published(pub_inst, &mut reg_auth, pending.tracked_borrow(t), start)
        } else {
            assert(rgen < wgen);
            let ghost ngen = (rgen + 1) as nat;
            assert(rl.frozen == Some(life_of(orig, ngen).key.first));
            assert(t == rl.frozen.unwrap());
            assert(rl.state(t) is Linked);
            assert(handoff_meta_matches(key, orig, rgen, orig.handoff_meta@[rgen]));
            let ghost rmeta_ho = orig.handoff_meta@[rgen];
            let ghost rmsg = rl.messages[idx].unwrap();
            assert(rmsg.stamp == rmeta_ho.link_stamp && rmsg.message == rmeta_ho.link_view);
            assert(rl.empties[idx] < rmsg.stamp);
            if start.contains(rmeta_ho.link_view) {
                point.get_timestamp_monotonic(start, rmeta_ho.link_view);
                assert(rmsg.stamp <= load.timestamp);
                assert(false);
            }
            assert(growing_life_valid(key, orig, ngen));
            let ghost next_lf = life_of(orig, ngen);
            assert(next_lf.key.first == t && next_lf.consumed == t);
            assert(next_lf.hold() is Free);
            assert(t < next_lf.end) by {
                if ngen < wgen {
                    assert(next_lf.frozen matches Some(nf) && next_lf.key.first < nf);
                    let ghost nf = next_lf.frozen.unwrap();
                    assert(next_lf.live(nf));
                } else {
                    assert(ngen == wgen);
                    assert(t < orig.writer@.end <= next_lf.end);
                }
            };
            assert(next_lf.state(t) is Published) by {
                assert(next_lf.live(t));
                assert(next_lf.rights_valid());
                assert(next_lf.marks.contains_key(t));
                assert(next_lf.links_consistent());
                assert(!(next_lf.state(t) is Retired));
                assert(!(next_lf.state(t) is Loaned));
                assert(!(next_lf.state(t) is Taken));
                if ngen < wgen {
                    assert(next_lf.frozen matches Some(nf) && t < nf);
                    assert(!next_lf.state(t).at_link());
                    assert(!(next_lf.state(t) is Claimed));
                } else {
                    assert(ngen == wgen);
                    assert(next_lf.frozen matches Some(fr) ==> fr == orig.writer@.end);
                    assert(next_lf.frozen matches Some(fr) ==> t != fr);
                    assert(!next_lf.state(t).at_link());
                    assert(!(next_lf.state(t) is Claimed));
                    assert(!(next_lf.state(t) is Freezing));
                    assert(!(next_lf.state(t) is Linked));
                }
            };
            assert(next_lf.records.contains_key(t));
            assert(pending.contains_key(t));
            let ghost pub_msg = next_lf.message(t).unwrap();
            assert(pending[t].1.0@.message == pub_msg);
            assert(pub_msg.message.contains(rmeta_ho.link_view));
            if start.contains(pub_msg.message) {
                ThreadView::contains_trans(start, pub_msg.message, rmeta_ho.link_view);
                assert(false);
            }
            record_empty_published(pub_inst, &mut reg_auth, pending.tracked_borrow(t), start)
        }
    };
    parts.journal = (reg_auth, pending);
    let ghost inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((inst, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    assert(life_of(parts, rgen) == rl);
    assert(parts.lives[rgen].1 == orig.lives[rgen].1);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen by {
        assert(orig.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert(life_of(parts, g) == life_of(orig, g));
        assert(life_of(parts, (g + 1) as nat) == life_of(orig, (g + 1) as nat));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(life_of(parts, g) == life_of(orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.journal.1 == orig.journal.1);
        assert(parts.writer@.end == orig.writer@.end);
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat) == life_of(orig, (g + 1) as nat));
        }
    };
    assert(growing_writer_valid(key, parts));
    (parts, empty_obs)
}

/// Lends the published front record and claims its FIFO journal receipt on a full Acquire load.
pub(in crate::queues) proof fn growing_lend_front<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked mut rl: Life<Option<R>, E, V>,
    tracked mut rl_reader: GhostVar<Reader<Option<R>, E>>,
    before_rl_parts: LifeParts<Option<R>, E, V>,
    before_rl: Life<Option<R>, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
    load: LoadData,
    start: ThreadView,
    after: ThreadView,
    observed: V,
) -> (tracked out: (
    GrowingSpscParts<R, E, V>,
    R,
    ClaimedPublication<R, V>,
    Ghost<FrontMessage<V>>,
    Ghost<AtomicPointsTo<V>>,
))
    requires
        old(reader).id() == key.reader,
        rmeta.id() == key.reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.claimed(), !old(reader)@.taken,
        !parts.lives.contains_key(rmeta@.generation),
        rl == before_rl,
        Life::from_parts(before_rl_parts) == before_rl,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                rmeta@.generation,
                (before_rl_parts, (Ghost((before_rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        start.contains(old(reader)@.seen),
        load.order == Ordering::Acquire,
        (key.payload)(observed),
        load_acquire(before_rl.points[before_rl.key.index(old(reader)@.ticket)], start, after, observed,
            load.timestamp, load.message_view),
    ensures
        growing_spsc_valid(key, out.0),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.ticket + 1,
            claim: Some(FrontClaim {
                slot: before_rl.key.cells[before_rl.key.index(old(reader)@.ticket) as int],
                stamp: load.timestamp,
                history: (key.claim_history)(out.4@),
            }),
            republished: false,
            seen: after,
            ..old(reader)@
        }),
        out.4@ == before_rl.points[before_rl.key.index(old(reader)@.ticket)],
        out.3@ == before_rl.message(old(reader)@.ticket).unwrap(),
        out.3@.stamp == load.timestamp && out.3@.word == observed && after.contains(out.3@.message),
        (before_rl.key.records)(before_rl.key.index(old(reader)@.ticket), Some(out.1), out.4@, out.3@),
        Some(out.2.registry()) == key.registry,
        out.2.record().ticket == old(reader)@.ticket,
        out.2.ready(out.3@.message),
        if old(reader)@.republished {
            &&& out.3@.message.contains(out.2.record().message.message)
            &&& out.2.record().cell == before_rl.key.cells[before_rl.key.index(old(reader)@.ticket) as int]
            &&& (key.same_item)(out.2.record().payload, out.1)
        } else {
            out.2.record() == (Publication {
                ticket: old(reader)@.ticket,
                cell: before_rl.key.cells[before_rl.key.index(old(reader)@.ticket) as int],
                message: out.3@,
                payload: out.1,
            })
        },
{
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost orig = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((before_rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost t = prior_r.ticket;
    assert(growing_life_valid(key, orig, rgen));
    let ghost idx = before_rl.key.index(t);
    before_rl.key.index_is_mod(t);
    assert(before_rl.hold() is Free);
    assert(before_rl.loaned_word.is_none());
    assert(before_rl.consumed == t);
    ThreadView::contains_trans(start, prior_r.seen, before_rl.floor);
    ThreadView::contains_trans(after, start, prior_r.seen);
    ThreadView::contains_trans(after, prior_r.seen, parts.reader_meta@.last_head.seen);
    parts.head.word().get_timestamp_monotonic(after, prior_r.seen);
    let ghost point = before_rl.points[idx];
    let tracked rec_opt = rl.lend(&mut rl_reader, load, start, after, observed);
    let ghost msg = before_rl.message(t).unwrap();
    assert(before_rl.records.contains_key(t));
    let tracked rec = rec_opt.tracked_unwrap();
    let ghost reg = key.registry.unwrap();
    assert(parts.journal.1.contains_key(t));
    let tracked (reg_auth, mut pending) = parts.journal;
    let tracked stored = pending.tracked_remove(t);
    let tracked claim = if prior_r.republished {
        assert(parts.front_republished == Some(t));
        claim_publication_item(stored, reg, t, before_rl.key.cells[idx as int], rec, key.same_item, msg.message)
    } else {
        assert(parts.front_republished.is_none());
        claim_publication(stored, reg, Publication {
            ticket: t, cell: before_rl.key.cells[idx as int], message: msg, payload: rec,
        })
    };
    parts.journal = (reg_auth, pending);
    parts.front_republished = None;
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    parts.reader.update(reader, ReaderProgress {
        ticket: t + 1,
        claim: Some(FrontClaim {
            slot: before_rl.key.cells[idx as int],
            stamp: load.timestamp,
            history: (key.claim_history)(point),
        }),
        republished: false,
        seen: after,
        ..prior_r
    });
    assert(life_of(parts, rgen) == rl);
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert(life_of(parts, g).frozen == life_of(orig, g).frozen);
        if g == rgen {
            assert(before_rl.frozen != Some(t));
        }
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert(parts.lives[rgen].1.0 == orig.lives[rgen].1.0);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen by {
        assert(orig.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.writer@.end == orig.writer@.end);
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        }
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert(rl.vacated == before_rl.vacated);
            assert forall |p: int| #[trigger] rl.records.contains_key(p) implies {
                let pi = rl.key.index(p);
                &&& p < parts.writer@.end
                &&& rl.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& if g == rgen && parts.front_republished == Some(p) {
                    stored_matches_item(parts.journal.1[p], rg, p, rl.key.cells[pi as int], r2, key.same_item, rl.message(p).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[p], rg, Publication {
                        ticket: p, cell: rl.key.cells[pi as int], message: rl.message(p).unwrap(), payload: r2,
                    })
                }
            } by {
                assert(p != t);
                assert(before_rl.records.contains_key(p));
                assert(parts.journal.1[p] == orig.journal.1[p]);
            };
        } else {
            let lf = life_of(parts, g);
            assert(lf == life_of(orig, g));
            assert(before_rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
            assert(before_rl.state(before_rl.frozen.unwrap()) is Linked);
            assert(before_rl.state(t) is Published);
            assert(t < before_rl.frozen.unwrap());
            super::chain_first_monotone(key, orig, (rgen + 1) as nat, g);
            assert forall |p: int| #[trigger] lf.records.contains_key(p) implies {
                let pi = lf.key.index(p);
                &&& p < parts.writer@.end
                &&& lf.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& (g > rgen ==> lf.message(p).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(p) {
                    stored_matches_item(parts.journal.1[p], rg, p, lf.key.cells[pi as int], r2, key.same_item, lf.message(p).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[p], rg, Publication {
                        ticket: p, cell: lf.key.cells[pi as int], message: lf.message(p).unwrap(), payload: r2,
                    })
                }
            } by {
                assert(lf.key.first <= p);
                assert(t < lf.key.first);
                assert(p != t);
                assert(parts.journal.1[p] == orig.journal.1[p]);
            };
        }
    };
    if wgen == rgen {
        assert(before_rl.state(t) is Published);
        assert(rl.state(t) is Loaned);
    }
    assert(growing_writer_valid(key, parts));
    (parts, rec, claim, Ghost(msg), Ghost(point))
}

/// Gives a loaned growing front back unchanged without touching the slot word.
pub(in crate::queues) proof fn growing_give_back_front<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
    tracked record: R,
    tracked claim: ClaimedPublication<R, V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        rmeta.id() == key.reader_meta,
        instance == rmeta@.instance,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.claimed(),
        life_of(parts, rmeta@.generation).reader@.lent == Some(Some(record)),
        Some(claim.registry()) == key.registry,
        claim.record().ticket == old(reader)@.ticket - 1,
        claim.ready(life_of(parts, rmeta@.generation).message(old(reader)@.ticket - 1).unwrap().message),
        if old(reader)@.republished {
            &&& life_of(parts, rmeta@.generation).message(old(reader)@.ticket - 1).unwrap().message.contains(claim.record().message.message)
            &&& claim.record().cell == rmeta@.life_key.cells[rmeta@.life_key.index(old(reader)@.ticket - 1) as int]
            &&& (key.same_item)(claim.record().payload, record)
        } else {
            claim.record() == (Publication {
                ticket: old(reader)@.ticket - 1,
                cell: rmeta@.life_key.cells[rmeta@.life_key.index(old(reader)@.ticket - 1) as int],
                message: life_of(parts, rmeta@.generation).message(old(reader)@.ticket - 1).unwrap(),
                payload: record,
            })
        },
    ensures
        growing_spsc_valid(key, out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.ticket - 1,
            claim: None,
            ..old(reader)@
        }),
{
    let ghost orig = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost t = prior_r.ticket - 1;
    assert(growing_life_valid(key, parts, rgen));
    let tracked (mut parts, mut rl, mut rl_reader, _, before_rl_g) =
        growing_open_front_life(key, parts, instance, reader, rmeta);
    let ghost before_rl = before_rl_g@;
    assert(rl.consumed == t);
    assert(rl.hold() is Loaned);
    rl.give_back(&mut rl_reader, Some(record));
    let tracked (reg_auth, mut pending) = parts.journal;
    let tracked stored = unclaim_publication(claim);
    pending.tracked_insert(t, stored);
    parts.journal = (reg_auth, pending);
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    parts.reader.update(reader, ReaderProgress {
        ticket: t, claim: None, ..prior_r
    });
    assert(life_of(parts, rgen) == rl);
    assert(parts.lives[rgen].1.0 == orig.lives[rgen].1.0);
    assert(parts.pending_handoff == orig.pending_handoff);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen by {
        assert(orig.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        if g == rgen {
            assert(before_rl.frozen != Some(t));
        }
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.writer@.end == orig.writer@.end);
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        }
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert(rl.vacated == before_rl.vacated);
            assert forall |p: int| #[trigger] rl.records.contains_key(p) implies {
                let pi = rl.key.index(p);
                &&& p < parts.writer@.end
                &&& rl.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& if g == rgen && parts.front_republished == Some(p) {
                    stored_matches_item(parts.journal.1[p], rg, p, rl.key.cells[pi as int], r2, key.same_item, rl.message(p).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[p], rg, Publication {
                        ticket: p, cell: rl.key.cells[pi as int], message: rl.message(p).unwrap(), payload: r2,
                    })
                }
            } by {
                if p == t {
                    assert(rl.records[t] == Some(record));
                    assert(rl.message(t) == before_rl.message(t));
                    assert(t < parts.writer@.end) by {
                        if rgen == wgen {
                            assert(growing_writer_valid(key, orig));
                            assert(before_rl.state(t) is Loaned);
                            assert(t < before_rl.end);
                        } else {
                            assert(before_rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
                            assert(before_rl.state(before_rl.frozen.unwrap()) is Linked);
                            assert(before_rl.state(t) is Loaned);
                            assert(t < before_rl.frozen.unwrap());
                            super::chain_first_monotone(key, orig, (rgen + 1) as nat, wgen);
                            assert(growing_writer_valid(key, orig));
                        }
                    };
                } else {
                    assert(before_rl.records.contains_key(p));
                    assert(parts.journal.1[p] == orig.journal.1[p]);
                }
            };
        } else {
            let lf = life_of(parts, g);
            assert(lf == life_of(orig, g));
            assert(before_rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
            assert(before_rl.state(before_rl.frozen.unwrap()) is Linked);
            assert(before_rl.state(t) is Loaned);
            assert(t < before_rl.frozen.unwrap());
            super::chain_first_monotone(key, orig, (rgen + 1) as nat, g);
            assert forall |p: int| #[trigger] lf.records.contains_key(p) implies {
                let pi = lf.key.index(p);
                &&& p < parts.writer@.end
                &&& lf.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& (g > rgen ==> lf.message(p).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& if g == rgen && parts.front_republished == Some(p) {
                    stored_matches_item(parts.journal.1[p], rg, p, lf.key.cells[pi as int], r2, key.same_item, lf.message(p).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[p], rg, Publication {
                        ticket: p, cell: lf.key.cells[pi as int], message: lf.message(p).unwrap(), payload: r2,
                    })
                }
            } by {
                assert(t < lf.key.first);
                assert(p != t);
                assert(parts.journal.1[p] == orig.journal.1[p]);
            };
        }
    };
    assert(t < parts.writer@.end) by {
        if rgen == wgen {
            assert(growing_writer_valid(key, orig));
            assert(before_rl.state(t) is Loaned);
        } else {
            assert(before_rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
            assert(before_rl.state(before_rl.frozen.unwrap()) is Linked);
            assert(before_rl.state(t) is Loaned);
            assert(t < before_rl.frozen.unwrap());
            super::chain_first_monotone(key, orig, (rgen + 1) as nat, wgen);
            assert(growing_writer_valid(key, orig));
        }
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Withdraws the loaned front slot's atomic word for a growing compact peek.
pub(in crate::queues) proof fn growing_withdraw_front_word<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
) -> (tracked out: (GrowingSpscParts<R, E, V>, AtomicPointsTo<V>))
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        rmeta.id() == key.reader_meta,
        instance == rmeta@.instance,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.claimed(),
    ensures
        growing_spsc_valid(key, out.0),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            loan_floor: Some((2, old(reader)@.loan_floor.unwrap().1)),
            ..old(reader)@
        }),
        out.1 == life_of(parts, rmeta@.generation).points[rmeta@.life_key.index(old(reader)@.ticket - 1)],
        out.1.loc() == rmeta@.life_key.cells[rmeta@.life_key.index(old(reader)@.ticket - 1) as int],
        (key.claim_history)(out.1) == old(reader)@.claim.unwrap().history,
        life_of(out.0, rmeta@.generation).loaned_word == Some((rmeta@.life_key.index(old(reader)@.ticket - 1), out.1)),
{
    let ghost orig = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let tracked (mut parts, mut rl, rl_reader, _, before_rl_g) =
        growing_open_front_life(key, parts, instance, reader, rmeta);
    let ghost before_rl = before_rl_g@;
    let tracked point = rl.withdraw_front_word(&rl_reader);
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)));
    parts.reader.update(reader, ReaderProgress {
        loan_floor: Some((2, prior_r.loan_floor.unwrap().1)),
        ..prior_r
    });
    assert(parts.lives.dom() =~= orig.lives.dom());
    assert(life_of(parts, rgen) == rl);
    assert(rl.all_points() == before_rl.all_points());
    assert(parts.lives[rgen].1.0 == orig.lives[rgen].1.0);
    assert(parts.pending_handoff == orig.pending_handoff);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen by {
        assert(orig.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert(life_of(parts, g).frozen == life_of(orig, g).frozen);
        assert(life_of(parts, g).link_view == life_of(orig, g).link_view);
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.journal == orig.journal);
        assert(parts.writer@.end == orig.writer@.end);
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert(rl.vacated == before_rl.vacated);
            assert(rl.records == before_rl.records);
            assert(rl.messages == before_rl.messages);
        } else {
            assert(life_of(parts, g) == life_of(orig, g));
        }
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        }
    };
    assert(growing_writer_valid(key, parts));
    (parts, point)
}

/// Restores a withdrawn growing front slot word back into the active consumer `Life`.
pub(in crate::queues) proof fn growing_restore_front_word<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
    tracked point: AtomicPointsTo<V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        rmeta.id() == key.reader_meta,
        instance == rmeta@.instance,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 2,
        old(reader)@.claimed(),
        (key.claim_history)(point) == old(reader)@.claim.unwrap().history,
        forall |a: AtomicPointsTo<V>, b: AtomicPointsTo<V>|
            #![trigger (key.claim_history)(a), (key.claim_history)(b)]
            (key.claim_history)(a) == (key.claim_history)(b) ==> a == b,
    ensures
        growing_spsc_valid(key, out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            loan_floor: Some((0, old(reader)@.loan_floor.unwrap().1)),
            ..old(reader)@
        }),
        life_of(out, rmeta@.generation).loaned_word.is_none(),
{
    let ghost orig = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let tracked (mut parts, mut rl, rl_reader, _, before_rl_g) =
        growing_open_front_life(key, parts, instance, reader, rmeta);
    let ghost before_rl = before_rl_g@;
    let ghost idx = before_rl.key.index(before_rl.consumed);
    assert(before_rl.loaned_word matches Some((li, lp)) && li == idx && before_rl.all_points()[idx] == lp);
    assert((key.claim_history)(before_rl.all_points()[idx]) == prior_r.claim.unwrap().history);
    assert((key.claim_history)(point) == (key.claim_history)(before_rl.loaned_word.unwrap().1));
    assert(point == before_rl.loaned_word.unwrap().1);
    rl.restore_front_word(&rl_reader, point);
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)));
    parts.reader.update(reader, ReaderProgress {
        loan_floor: Some((0, prior_r.loan_floor.unwrap().1)),
        ..prior_r
    });
    assert(parts.lives.dom() =~= orig.lives.dom());
    assert(life_of(parts, rgen) == rl);
    assert(rl.all_points() == before_rl.all_points());
    assert(parts.lives[rgen].1.0 == orig.lives[rgen].1.0);
    assert(parts.pending_handoff == orig.pending_handoff);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen by {
        assert(orig.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert(life_of(parts, g).frozen == life_of(orig, g).frozen);
        assert(life_of(parts, g).link_view == life_of(orig, g).link_view);
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.journal == orig.journal);
        assert(parts.writer@.end == orig.writer@.end);
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert(rl.vacated == before_rl.vacated);
            assert(rl.records == before_rl.records);
            assert(rl.messages == before_rl.messages);
        } else {
            assert(life_of(parts, g) == life_of(orig, g));
        }
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        }
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Extracts the consumer front slot's atomic word for clearing (`take`) or rollback (`republish`).
pub(in crate::queues) proof fn growing_extract_front_word<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked reader: &PhysicalReader,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
) -> (tracked out: (
    AtomicPointsTo<V>,
    GrowingSpscParts<R, E, V>,
    Life<Option<R>, E, V>,
    GhostVar<Reader<Option<R>, E>>,
    Ghost<LifeParts<Option<R>, E, V>>,
    Ghost<Life<Option<R>, E, V>>,
))
    requires
        growing_spsc_valid(key, parts),
        reader.id() == key.reader,
        rmeta.id() == key.reader_meta,
        instance == rmeta@.instance,
        reader@.loan_floor matches Some((tag, _)) && tag == 0,
        reader@.claimed() || reader@.taken,
    ensures
        !out.1.lives.contains_key(rmeta@.generation),
        Life::from_parts(out.4@) == out.5@,
        out.5@.valid(),
        out.5@.loaned_word.is_none(),
        out.5@.key == rmeta@.life_key,
        out.5@.instance == instance,
        out.5@.consumed == reader@.ticket - 1,
        out.3.id() == out.5@.key.reader,
        out.3@ == out.5@.reader@,
        out.2.without_word(out.5@, out.5@.key.index(out.5@.consumed)),
        out.0 == out.5@.points[out.5@.key.index(out.5@.consumed)],
        out.0.loc() == out.5@.key.cells[out.5@.key.index(out.5@.consumed) as int],
        reader@.claimed() ==> (key.claim_history)(out.0) == reader@.claim.unwrap().history,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: out.1.lives.insert(
                rmeta@.generation,
                (out.4@, (Ghost((instance, rmeta@.share_id, rmeta@.marker_claim)), out.3)),
            ),
            ..out.1
        }),
{
    let ghost orig = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    assert(growing_life_valid(key, orig, rmeta@.generation));
    let tracked (parts, mut rl, rl_reader, before_rl_parts, before_rl) =
        growing_open_front_life(key, parts, instance, reader, rmeta);
    assert(!(rl.hold() is Free));
    let ghost slot = rl.key.index(rl.consumed);
    rl.key.index_is_mod(rl.consumed);
    rl.slot_words(slot);
    let tracked point = rl.extract_word(slot);
    (point, parts, rl, rl_reader, before_rl_parts, before_rl)
}

/// Clears a loaned growing front slot into `Taken`, returning the vacancy right `E`.
pub(in crate::queues) proof fn growing_take_front<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked mut rl: Life<Option<R>, E, V>,
    tracked mut rl_reader: GhostVar<Reader<Option<R>, E>>,
    before_rl_parts: LifeParts<Option<R>, E, V>,
    before_rl: Life<Option<R>, E, V>,
    tracked vacancy: E,
    tracked point: AtomicPointsTo<V>,
    clear: StoreData,
    start: ThreadView,
    cleared: ThreadView,
    after: ThreadView,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut GrowingReaderToken<R, E, V>,
) -> (tracked out: (GrowingSpscParts<R, E, V>, E))
    requires
        old(reader).id() == key.reader,
        old(rmeta).id() == key.reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.claimed(),
        !parts.lives.contains_key(old(rmeta)@.generation),
        Life::from_parts(before_rl_parts) == before_rl,
        before_rl.loaned_word.is_none(),
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                old(rmeta)@.generation,
                (before_rl_parts, (Ghost((before_rl.instance, old(rmeta)@.share_id, old(rmeta)@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        rl.without_word(before_rl, before_rl.key.index(before_rl.consumed)),
        start.contains(old(reader)@.seen),
        clear.order == Ordering::Relaxed,
        after.contains(cleared),
        store_relaxed(before_rl.points[before_rl.key.index(before_rl.consumed)], point, start, cleared,
            key.vacancy, clear.timestamp, clear.message_view),
        (before_rl.key.vacant)(before_rl.key.index(before_rl.consumed), vacancy, after),
    ensures
        growing_spsc_valid(key, out.0),
        out.1 == vacancy,
        life_of(out.0, old(rmeta)@.generation).reader@.taken == Some(vacancy),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            claim: None, taken: true, seen: after, ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@ == (GrowingReaderMeta {
            taken_vacancy: Some(vacancy), ..old(rmeta)@
        }),
{
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost orig = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((before_rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost prior_rm = rmeta@;
    let ghost t = before_rl.consumed;
    assert(growing_life_valid(key, orig, rgen));
    ThreadView::contains_trans(start, prior_r.seen, before_rl.floor);
    ThreadView::contains_trans(after, cleared, start);
    ThreadView::contains_trans(after, start, prior_r.seen);
    ThreadView::contains_trans(after, prior_r.seen, parts.reader_meta@.last_head.seen);
    parts.head.word().get_timestamp_monotonic(after, prior_r.seen);
    let tracked held = rl.take(before_rl, &mut rl_reader, vacancy, point, clear, start, cleared, after);
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, prior_rm.share_id, prior_rm.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    parts.reader.update(reader, ReaderProgress {
        claim: None, taken: true, seen: after, ..prior_r
    });
    parts.reader_meta.update(rmeta, GrowingReaderMeta {
        taken_vacancy: Some(vacancy), ..prior_rm
    });
    assert(life_of(parts, rgen) == rl);
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        if g == rgen {
            assert(before_rl.frozen != Some(t));
        }
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.journal == orig.journal);
        assert(parts.writer@.end == orig.writer@.end);
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert(rl.vacated == before_rl.vacated);
            assert forall |p: int| #[trigger] rl.records.contains_key(p) implies {
                let pi = rl.key.index(p);
                &&& p < parts.writer@.end
                &&& rl.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& if g == rgen && parts.front_republished == Some(p) {
                    stored_matches_item(parts.journal.1[p], rg, p, rl.key.cells[pi as int], r2, key.same_item, rl.message(p).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[p], rg, Publication {
                        ticket: p, cell: rl.key.cells[pi as int], message: rl.message(p).unwrap(), payload: r2,
                    })
                }
            } by {
                assert(before_rl.records.contains_key(p));
                assert(p != t);
                before_rl.live_slots_differ(p, t);
                assert(rl.message(p) == before_rl.message(p));
            };
            assert forall |i: usize| i < key.slots implies
                rl.floor.contains((#[trigger] rl.all_points()[i]).hist().thread_view(rl.empties[i])) by {
                if i == before_rl.key.index(t) {
                    assert(rl.empties[i] == clear.timestamp);
                    assert(rl.points[i].hist().thread_view(clear.timestamp) == clear.message_view);
                    ThreadView::contains_trans(after, cleared, clear.message_view);
                } else {
                    assert(before_rl.floor.contains(before_rl.all_points()[i].hist().thread_view(before_rl.empties[i])));
                    ThreadView::contains_trans(after, start, before_rl.floor);
                    ThreadView::contains_trans(after, before_rl.floor, before_rl.all_points()[i].hist().thread_view(before_rl.empties[i]));
                }
            };
        } else {
            assert(life_of(parts, g) == life_of(orig, g));
        }
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        }
    };
    if wgen == rgen {
        assert(before_rl.state(t) is Loaned);
        assert(rl.state(t) is Taken);
        assert forall |et: int, ev: ThreadView| #[trigger] registry_empties(parts.journal.0).contains((et, ev)) implies {
            let eidx = rl.key.index(et);
            &&& et <= parts.writer@.end
            &&& (et == parts.writer@.end ==> {
                ||| (rl.all_points()[eidx].get_timestamp(ev) matches Some(s) && s <= rl.empties[eidx])
                ||| (parts.writer_meta@.prev_link_view matches Some(lv) && !ev.contains(lv))
            })
        } by {
            if et == parts.writer@.end {
                let eidx = rl.key.index(et);
                if before_rl.all_points()[eidx].get_timestamp(ev) matches Some(s) && s <= before_rl.empties[eidx] {
                    rl.all_points()[eidx].get_timestamp_loc(before_rl.all_points()[eidx], ev);
                    if eidx == before_rl.key.index(t) {
                        before_rl.slot_words(eidx);
                        ThreadView::contains_trans(start, prior_r.seen, before_rl.floor);
                        before_rl.points[eidx].get_timestamp_monotonic(start, before_rl.floor);
                        assert(before_rl.empties[eidx] < clear.timestamp);
                    }
                }
            }
        };
    }
    assert(growing_writer_valid(key, parts));
    (parts, held)
}

/// Retires a taken growing front slot, advancing `rl.consumed` and clearing `front_republished`.
pub(in crate::queues) proof fn growing_retire_front<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked instance: TicketInstance,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut GrowingReaderToken<R, E, V>,
    tracked vacancy: E,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        old(rmeta).id() == key.reader_meta,
        instance == old(rmeta)@.instance,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.taken,
        old(rmeta)@.taken_vacancy == Some(vacancy),
    ensures
        growing_spsc_valid(key, out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            taken: false, republished: false, ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@ == (GrowingReaderMeta {
            taken_vacancy: None, ..old(rmeta)@
        }),
        life_of(out, old(rmeta)@.generation).consumed == old(reader)@.ticket,
{
    let ghost orig = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost prior_rm = rmeta@;
    let ghost rgen = prior_rm.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let tracked (mut parts, mut rl, mut rl_reader, _, before_rl_g) =
        growing_open_front_life(key, parts, instance, reader, rmeta);
    let ghost before_rl = before_rl_g@;
    let ghost t = before_rl.consumed;
    let ghost idx = before_rl.key.index(t);
    before_rl.key.index_is_mod(t);
    let ghost floor = before_rl.floor;
    rl.retire(&mut rl_reader, vacancy);
    let ghost retirement = SlotRetirement {
        loc: before_rl.key.cells[idx as int],
        ticket: t,
        clear: before_rl.empties[idx],
        seen: floor,
    };
    // Every existing head timestamp has position <= 2 * published <= 2 * t, so head_carries holds vacuously.
    assert(head_carries(parts.head, retirement)) by {
        assert forall |stamp: nat| #[trigger] parts.head.positions().contains_key(stamp)
            && 2 * retirement.ticket < parts.head.positions()[stamp]
            implies parts.head.word().hist().thread_view(stamp).contains(retirement.seen) by {
            assert(parts.head.word().hist().contains_timestamp(stamp));
            assert(stamp <= parts.head.tip());
            assert(parts.head.positions()[stamp] <= parts.head.positions()[parts.head.tip()]);
            assert(parts.head.positions()[parts.head.tip()] % 2 == 0);
            assert(parts.head.positions()[parts.head.tip()] == 2 * prior_r.published);
            assert(prior_r.published <= t);
            assert(false);
        };
    };
    assert(orig.retired.contains_key(rgen));
    assert(parts.retired == orig.retired);
    let tracked mut rmap = parts.retired.tracked_remove(rgen);
    rmap.tracked_insert(idx, Ghost(retirement));
    parts.retired.tracked_insert(rgen, rmap);
    parts.front_republished = None;
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, prior_rm.share_id, prior_rm.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    parts.reader.update(reader, ReaderProgress {
        taken: false, republished: false, ..prior_r
    });
    parts.reader_meta.update(rmeta, GrowingReaderMeta {
        taken_vacancy: None, ..prior_rm
    });
    assert(life_of(parts, rgen) == rl);
    assert(rl.consumed == t + 1 == prior_r.ticket);
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        if g == rgen {
            assert(before_rl.frozen != Some(t));
        }
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert forall |i: usize| #[trigger] parts.retired[g].contains_key(i) implies {
                &&& i < key.slots
                &&& rl.vacated.contains_key(i)
                &&& parts.retired[g][i]@.ticket == rl.vacated[i].ticket
                &&& parts.retired[g][i]@.seen == rl.vacated[i].seen
                &&& head_carries(parts.head, parts.retired[g][i]@)
            } by {
                if i == idx {
                    assert(parts.retired[g][i]@ == retirement);
                } else {
                    assert(orig.retired[g].contains_key(i));
                }
            };
            assert forall |p: int| #[trigger] rl.records.contains_key(p) implies {
                let pi = rl.key.index(p);
                &&& p < parts.writer@.end
                &&& rl.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& stored_matches(parts.journal.1[p], rg, Publication {
                    ticket: p, cell: rl.key.cells[pi as int], message: rl.message(p).unwrap(), payload: r2,
                })
            } by {
                assert(before_rl.records.contains_key(p));
                assert(p != t);
                assert(orig.front_republished != Some(p));
            };
        }
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Republishes a rejected item back into the taken growing front slot after sink refusal.
pub(in crate::queues) proof fn growing_republish_front<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked mut rl: Life<Option<R>, E, V>,
    tracked mut rl_reader: GhostVar<Reader<Option<R>, E>>,
    before_rl_parts: LifeParts<Option<R>, E, V>,
    before_rl: Life<Option<R>, E, V>,
    tracked record: R,
    tracked claim: ClaimedPublication<R, V>,
    tracked point: AtomicPointsTo<V>,
    word: V,
    store: StoreData,
    start: ThreadView,
    after: ThreadView,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut GrowingReaderToken<R, E, V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        old(reader).id() == key.reader,
        old(rmeta).id() == key.reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.taken,
        !parts.lives.contains_key(old(rmeta)@.generation),
        Life::from_parts(before_rl_parts) == before_rl,
        before_rl.loaned_word.is_none(),
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                old(rmeta)@.generation,
                (before_rl_parts, (Ghost((before_rl.instance, old(rmeta)@.share_id, old(rmeta)@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        rl.without_word(before_rl, before_rl.key.index(before_rl.consumed)),
        start.contains(old(reader)@.seen),
        (key.payload)(word),
        store.order == Ordering::Release,
        store_release(before_rl.points[before_rl.key.index(before_rl.consumed)], point, start, after,
            word, store.timestamp, store.message_view),
        (before_rl.key.records)(before_rl.key.index(before_rl.consumed), Some(record), point,
            FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        Some(claim.registry()) == key.registry,
        claim.record().ticket == before_rl.consumed,
        old(reader)@.seen.contains(claim.record().message.message),
        claim.ready(start),
        claim.record().cell == before_rl.key.cells[before_rl.key.index(before_rl.consumed) as int],
        (key.same_item)(claim.record().payload, record),
    ensures
        growing_spsc_valid(key, out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.ticket - 1,
            taken: false,
            republished: true,
            seen: after,
            ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@ == (GrowingReaderMeta {
            taken_vacancy: None, ..old(rmeta)@
        }),
{
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost orig = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((before_rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost prior_rm = rmeta@;
    let ghost t = before_rl.consumed;
    assert(growing_life_valid(key, orig, rgen));
    ThreadView::contains_trans(start, prior_r.seen, before_rl.floor);
    ThreadView::contains_trans(after, start, prior_r.seen);
    ThreadView::contains_trans(after, prior_r.seen, parts.reader_meta@.last_head.seen);
    parts.head.word().get_timestamp_monotonic(after, prior_r.seen);
    claim.ready_later(start, after);
    ThreadView::contains_trans(after, prior_r.seen, claim.record().message.message);
    rl.republish(before_rl, &mut rl_reader, Some(record), point, word, store, start, after);
    let tracked (reg_auth, mut pending) = parts.journal;
    let tracked stored = unclaim_publication(claim);
    pending.tracked_insert(t, stored);
    parts.journal = (reg_auth, pending);
    parts.front_republished = Some(t);
    let ghost rl_inst = rl.instance;
    parts.lives.tracked_insert(rgen, (rl.pack(), (Ghost((rl_inst, prior_rm.share_id, prior_rm.marker_claim)), rl_reader)));
    assert(parts.lives.dom() =~= orig.lives.dom());
    parts.reader.update(reader, ReaderProgress {
        ticket: t, taken: false, republished: true, seen: after, ..prior_r
    });
    parts.reader_meta.update(rmeta, GrowingReaderMeta {
        taken_vacancy: None, ..prior_rm
    });
    assert(life_of(parts, rgen) == rl);
    assert(t < parts.writer@.end) by {
        if rgen == wgen {
            assert(growing_writer_valid(key, orig));
            assert(before_rl.state(t) is Taken);
        } else {
            assert(before_rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
            assert(before_rl.state(before_rl.frozen.unwrap()) is Linked);
            assert(before_rl.state(t) is Taken);
            assert(t < before_rl.frozen.unwrap());
            super::chain_first_monotone(key, orig, (rgen + 1) as nat, wgen);
            assert(growing_writer_valid(key, orig));
        }
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        if g == rgen {
            assert(before_rl.frozen != Some(t));
        }
        assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        assert(life_of(parts, (g + 1) as nat).instance == life_of(orig, (g + 1) as nat).instance);
    };
    assert(parts.lives[rgen].1.0 == orig.lives[rgen].1.0);
    assert(parts.pending_handoff == orig.pending_handoff);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> rgen <= g <= wgen by {
        assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
    };
    let ghost min_g = match parts.pending_handoff { Some((pg, _)) => pg, None => rgen };
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> min_g <= g < wgen by {
        assert(orig.handoff_meta@.contains_key(g) <==> min_g <= g < wgen);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        assert(parts.entry_bounds[g] == orig.entry_bounds[g]);
        assert(parts.retired[g] == orig.retired[g]);
        assert(parts.head == orig.head);
        assert(parts.writer@.end == orig.writer@.end);
        if g < wgen {
            assert(life_of(parts, (g + 1) as nat).key == life_of(orig, (g + 1) as nat).key);
        }
        if g == rgen {
            assert(life_of(parts, g) == rl);
            assert(rl.vacated == before_rl.vacated);
            assert forall |p: int| #[trigger] rl.records.contains_key(p) implies {
                let pi = rl.key.index(p);
                &&& p < parts.writer@.end
                &&& rl.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& if g == rgen && parts.front_republished == Some(p) {
                    stored_matches_item(parts.journal.1[p], rg, p, rl.key.cells[pi as int], r2, key.same_item, rl.message(p).unwrap().message)
                } else {
                    stored_matches(parts.journal.1[p], rg, Publication {
                        ticket: p, cell: rl.key.cells[pi as int], message: rl.message(p).unwrap(), payload: r2,
                    })
                }
            } by {
                if p == t {
                    assert(rl.records[t] == Some(record));
                } else {
                    assert(before_rl.records.contains_key(p));
                    before_rl.live_slots_differ(p, t);
                    assert(rl.message(p) == before_rl.message(p));
                    assert(parts.journal.1[p] == orig.journal.1[p]);
                    assert(orig.front_republished != Some(p));
                }
            };
            assert forall |i: usize| i < key.slots implies
                rl.floor.contains((#[trigger] rl.all_points()[i]).hist().thread_view(rl.empties[i])) by {
                assert(before_rl.floor.contains(before_rl.all_points()[i].hist().thread_view(before_rl.empties[i])));
                ThreadView::contains_trans(after, start, before_rl.floor);
                ThreadView::contains_trans(after, before_rl.floor, before_rl.all_points()[i].hist().thread_view(before_rl.empties[i]));
                if i == before_rl.key.index(t) {
                    before_rl.slot_words(i);
                    assert(rl.empties[i] == before_rl.empties[i]);
                    assert(before_rl.points[i].hist().contains_timestamp(before_rl.empties[i]));
                    assert(rl.points[i].hist().get(before_rl.empties[i]) == before_rl.points[i].hist().get(before_rl.empties[i]));
                }
            };
        } else {
            let lf = life_of(parts, g);
            assert(lf == life_of(orig, g));
            assert(before_rl.frozen == Some(life_of(orig, (rgen + 1) as nat).key.first));
            assert(before_rl.state(before_rl.frozen.unwrap()) is Linked);
            assert(before_rl.state(t) is Taken);
            assert(t < before_rl.frozen.unwrap());
            super::chain_first_monotone(key, orig, (rgen + 1) as nat, g);
            assert forall |p: int| #[trigger] lf.records.contains_key(p) implies {
                let pi = lf.key.index(p);
                &&& p < parts.writer@.end
                &&& lf.records[p] matches Some(r2)
                &&& parts.journal.1.contains_key(p)
                &&& key.registry matches Some(rg)
                &&& (g > rgen ==> lf.message(p).unwrap().message.contains(parts.handoff_meta@[(g - 1) as nat].link_view))
                &&& stored_matches(parts.journal.1[p], rg, Publication {
                    ticket: p, cell: lf.key.cells[pi as int], message: lf.message(p).unwrap(), payload: r2,
                })
            } by {
                assert(t < lf.key.first);
                assert(p != t);
                assert(parts.journal.1[p] == orig.journal.1[p]);
            };
        }
    };
    if wgen == rgen {
        assert(before_rl.state(t) is Taken);
        assert(rl.state(t) is Published);
        assert forall |et: int, ev: ThreadView| #[trigger] registry_empties(parts.journal.0).contains((et, ev)) implies {
            let eidx = rl.key.index(et);
            &&& et <= parts.writer@.end
            &&& (et == parts.writer@.end ==> {
                ||| (rl.all_points()[eidx].get_timestamp(ev) matches Some(s) && s <= rl.empties[eidx])
                ||| (parts.writer_meta@.prev_link_view matches Some(lv) && !ev.contains(lv))
            })
        } by {
            if et == parts.writer@.end {
                let eidx = rl.key.index(et);
                if before_rl.all_points()[eidx].get_timestamp(ev) matches Some(s) && s <= before_rl.empties[eidx] {
                    rl.all_points()[eidx].get_timestamp_loc(before_rl.all_points()[eidx], ev);
                }
            }
        };
    }
    let ghost tidx = before_rl.key.index(t);
    before_rl.key.index_is_mod(t);
    rl.slot_words(tidx);
    assert(rl.all_points()[tidx] == point);
    assert(seen_at(rl.all_points()[tidx], after, store.timestamp));
    assert(growing_writer_valid(key, parts));
    parts
}

/// Consumes the old chunk's `Life` upon observing `LINK` with Acquire, advancing `reader_meta` to
/// generation `old_gen + 1` and leaving `old_gen` in `pending_handoff` for immediate table withdrawal.
pub(in crate::queues) proof fn growing_read_link<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked rl: Life<Option<R>, E, V>,
    tracked rl_reader: GhostVar<Reader<Option<R>, E>>,
    before_rl_parts: LifeParts<Option<R>, E, V>,
    before_rl: Life<Option<R>, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut GrowingReaderToken<R, E, V>,
    load: LoadData,
    start: ThreadView,
    after: ThreadView,
    observed: V,
) -> (tracked out: (
    GrowingSpscParts<R, E, V>,
    Handoff<Option<R>, E, V>,
    Ghost<HandoffMeta<R, E, V>>,
))
    requires
        old(reader).id() == key.reader,
        old(rmeta).id() == key.reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        !old(reader)@.claimed(), !old(reader)@.taken,
        !parts.lives.contains_key(old(rmeta)@.generation),
        rl == before_rl,
        Life::from_parts(before_rl_parts) == before_rl,
        growing_spsc_valid(key, GrowingSpscParts {
            lives: parts.lives.insert(
                old(rmeta)@.generation,
                (before_rl_parts, (Ghost((before_rl.instance, old(rmeta)@.share_id, old(rmeta)@.marker_claim)), rl_reader)),
            ),
            ..parts
        }),
        start.contains(old(reader)@.seen),
        load.order == Ordering::Acquire,
        observed == key.link,
        load_acquire(before_rl.points[before_rl.key.index(old(reader)@.ticket)], start, after, observed,
            load.timestamp, load.message_view),
    ensures
        growing_spsc_valid(key, out.0),
        !old(reader)@.republished,
        out.0.pending_handoff == Some((old(rmeta)@.generation, out.2@)),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            loan_floor: Some((1, after)), seen: after, republished: false, ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@.generation == old(rmeta)@.generation + 1,
        final(rmeta)@.life_key.first == old(reader)@.ticket,
        final(rmeta)@.life_key.cells == out.2@.next_cells,
        final(rmeta)@.life_key.vacant == out.2@.next_vacant,
        final(rmeta)@.life_key.records == out.2@.next_records,
        final(rmeta)@.life_key.link_records == out.2@.next_link_records,
        final(rmeta)@.life_key.initial == out.2@.next_initial,
        final(rmeta)@.instance == out.2@.next_instance,
        final(rmeta)@.entry_bound == out.2@.next_entry_bound,
        final(rmeta)@.share_id == out.2@.next_share_id,
        final(rmeta)@.marker_claim == out.2@.next_marker_claim,
        final(rmeta)@.last_head == old(rmeta)@.last_head,
        final(rmeta)@.pending_handoff == Some((old(rmeta)@.generation, out.2@)),
        final(rmeta)@.taken_vacancy.is_none(),
        out.2@.old_share_id == old(rmeta)@.share_id,
        out.2@.old_marker_claim == old(rmeta)@.marker_claim,
        out.1.position == old(reader)@.ticket,
        out.1.stamp == load.timestamp,
        out.1.consumer == after,
        out.1.link_view == load.message_view,
        out.1.message == (FrontMessage {
            stamp: load.timestamp, word: key.link, message: load.message_view,
        }),
        after.contains(out.1.link_view),
        out.2@.position == old(reader)@.ticket,
        out.2@.link_stamp == load.timestamp,
        out.2@.link_word == key.link,
        out.2@.link_view == load.message_view,
        out.2@.link_cell == before_rl.key.cells[before_rl.key.index(old(reader)@.ticket) as int],
        out.2@.next_first == old(reader)@.ticket,
        after.contains(out.2@.next_initial),
        (before_rl.key.link_records)(before_rl.key.index(old(reader)@.ticket), out.1.link,
            out.1.points[before_rl.key.index(old(reader)@.ticket)], out.1.message),
        forall |i: usize| #[trigger] out.1.rest.contains_key(i) <==>
            (i < key.slots && i != before_rl.key.index(old(reader)@.ticket)),
        forall |i: usize| #[trigger] out.1.rest.contains_key(i) ==>
            (before_rl.key.vacant)(i, out.1.rest[i], after),
        out.1.points == before_rl.points,
        out.1.empties == before_rl.empties,
        forall |i: usize| #[trigger] out.1.points.contains_key(i) <==> i < key.slots,
        forall |i: usize| #[trigger] out.1.empties.contains_key(i) <==> i < key.slots,
        forall |i: usize| i < key.slots ==> {
            &&& (#[trigger] out.1.points[i]).loc() == before_rl.key.cells[i as int]
            &&& crate::queues::verus::growing_physical::life::seen_at(out.1.points[i], after, out.1.empties[i])
            &&& after.contains(out.1.points[i].hist().thread_view(out.1.empties[i]))
            &&& out.1.points[i].covers_messages(out.1.empties[i], after)
            &&& crate::queues::verus::front_history::front_history(
                out.1.points[i], out.1.empties[i], key.vacancy,
                if i == before_rl.key.index(old(reader)@.ticket) { Some(out.1.message) } else { None },
            )
        },
        // The next chunk's first slot cannot hold LINK (strictly before any LINK in next chunk).
        life_of(out.0, final(rmeta)@.generation).frozen matches Some(fr) ==>
            final(rmeta)@.life_key.first < fr,
{
    let ghost rgen = rmeta@.generation;
    let ghost ngen = (rgen + 1) as nat;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost orig = GrowingSpscParts {
        lives: parts.lives.insert(
            rgen,
            (before_rl_parts, (Ghost((before_rl.instance, rmeta@.share_id, rmeta@.marker_claim)), rl_reader)),
        ),
        ..parts
    };
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost prior_rm = rmeta@;
    let ghost t = prior_r.ticket;
    assert(growing_life_valid(key, orig, rgen));
    assert(before_rl.hold() is Free);
    assert(before_rl.loaned_word.is_none());
    assert(before_rl.consumed == t);
    ThreadView::contains_trans(start, prior_r.seen, before_rl.floor);
    ThreadView::contains_trans(after, start, prior_r.seen);
    ThreadView::contains_trans(after, prior_r.seen, prior_rm.last_head.seen);
    assert forall |i: usize| i < key.slots implies
        after.contains((#[trigger] before_rl.points[i]).hist().thread_view(before_rl.empties[i])) by {
        assert(before_rl.all_points()[i] == before_rl.points[i]);
        assert(before_rl.floor.contains(before_rl.all_points()[i].hist().thread_view(before_rl.empties[i])));
        ThreadView::contains_trans(after, start, before_rl.floor);
        ThreadView::contains_trans(after, before_rl.floor, before_rl.points[i].hist().thread_view(before_rl.empties[i]));
    };
    parts.head.word().get_timestamp_monotonic(after, prior_r.seen);
    let tracked handoff = rl.read_link(&rl_reader, load, start, after, observed);
    assert(!prior_r.republished) by {
        if prior_r.republished {
            assert(orig.front_republished == Some(t));
            assert(before_rl.state(t) is Published);
            assert(before_rl.state(t) is Linked);
            assert(false);
        }
    };
    // Because `before_rl` has `state(t) is Linked`, `rgen < wgen`.
    assert(rgen < wgen) by {
        if rgen == wgen {
            assert(growing_writer_valid(key, orig));
            if !orig.writer@.reserved {
                assert(before_rl.frozen.is_none());
            } else if !orig.writer_meta@.growing {
                assert(before_rl.frozen.is_none());
            } else if before_rl.frozen.is_some() {
                assert(before_rl.state(before_rl.frozen.unwrap()) is Freezing);
            }
            assert(false);
        }
    };
    assert(orig.handoff_meta@.contains_key(rgen));
    assert(handoff_meta_matches(key, orig, rgen, orig.handoff_meta@[rgen]));
    let ghost meta = orig.handoff_meta@[rgen];
    assert(meta.position == t);
    assert(meta.link_stamp == load.timestamp);
    assert(meta.link_view == handoff.link_view);
    ThreadView::contains_trans(after, handoff.link_view, meta.next_initial);
    assert(growing_life_valid(key, orig, ngen));
    let ghost next_lf = life_of(orig, ngen);
    assert(next_lf.key.first == t);
    assert(next_lf.consumed == t);
    assert(next_lf.floor == next_lf.key.initial);
    if ngen == wgen && next_lf.frozen.is_some() {
        assert(growing_writer_valid(key, orig));
        assert(key.window_size() >= 2);
        assert(next_lf.frozen == Some(orig.writer@.end));
        if orig.writer_meta@.entered {
            assert(2 * next_lf.key.first <= orig.writer@.floor.position);
            assert(orig.writer@.tickets.positions().epoch == orig.writer@.floor.position + key.window_size());
        } else {
            assert(orig.writer@.tickets.positions().epoch == 2 * next_lf.key.first + key.window_size());
        }
        assert(next_lf.key.first < next_lf.frozen.unwrap());
    }
    let tracked _old_bound = parts.entry_bounds.tracked_remove(rgen);
    let tracked _old_retired = parts.retired.tracked_remove(rgen);
    parts.front_republished = None;
    parts.pending_handoff = Some((rgen, meta));
    parts.reader.update(reader, ReaderProgress {
        loan_floor: Some((1, after)), seen: after, republished: false, ..prior_r
    });
    parts.reader_meta.update(rmeta, GrowingReaderMeta {
        generation: ngen,
        life_key: next_lf.key,
        instance: next_lf.instance,
        entry_bound: meta.next_entry_bound,
        share_id: meta.next_share_id,
        marker_claim: meta.next_marker_claim,
        last_head: prior_rm.last_head,
        pending_handoff: Some((rgen, meta)),
        taken_vacancy: None,
    });
    assert(life_of(parts, ngen) == next_lf);
    assert forall |g: nat| #[trigger] parts.lives.contains_key(g) <==> ngen <= g <= wgen by {
        if g != rgen {
            assert(orig.lives.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> ngen <= g <= wgen by {
        if g != rgen {
            assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    assert forall |g: nat| #[trigger] parts.retired.contains_key(g) <==> ngen <= g <= wgen by {
        if g != rgen {
            assert(orig.retired.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    assert forall |g: nat| ngen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
    };
    assert forall |g: nat| ngen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
    };
    assert(growing_writer_valid(key, parts));
    (parts, handoff, Ghost(meta))
}

/// Clears `pending_handoff` and removes `old_gen` from `handoff_meta` atomically with `HandoffTableInvariant`.
pub(in crate::queues) proof fn growing_take_handoff_meta<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut GrowingReaderToken<R, E, V>,
    tracked meta_auth: &mut GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    old_gen: nat,
    meta: HandoffMeta<R, E, V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        old(reader).id() == key.reader,
        old(rmeta).id() == key.reader_meta,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 1,
        old(rmeta)@.pending_handoff == Some((old_gen, meta)),
        old(meta_auth).id() == key.handoff_meta,
    ensures
        growing_spsc_valid(key, out),
        out.pending_handoff.is_none(),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            loan_floor: Some((0, old(reader)@.seen)), ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@ == (GrowingReaderMeta {
            pending_handoff: None, ..old(rmeta)@
        }),
        old(meta_auth)@.contains_key(old_gen),
        old(meta_auth)@[old_gen] == meta,
        final(meta_auth).id() == old(meta_auth).id(),
        final(meta_auth)@ == old(meta_auth)@.remove(old_gen),
{
    let ghost orig = parts;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost prior_rm = rmeta@;
    let ghost rgen = prior_rm.generation;
    let ghost wgen = parts.writer_meta@.generation;
    meta_auth.agree(&parts.handoff_meta);
    assert(old_gen + 1 == rgen);
    assert(meta_auth@.contains_key(old_gen));
    assert(meta_auth@[old_gen] == meta);
    let ghost next_handoff_meta = parts.handoff_meta@.remove(old_gen);
    meta_auth.update(&mut parts.handoff_meta, next_handoff_meta);
    parts.pending_handoff = None;
    parts.reader.update(reader, ReaderProgress {
        loan_floor: Some((0, prior_r.seen)), ..prior_r
    });
    parts.reader_meta.update(rmeta, GrowingReaderMeta {
        pending_handoff: None, ..prior_rm
    });
    assert forall |g: nat| #[trigger] parts.handoff_meta@.contains_key(g) <==> rgen <= g < wgen by {
        if g != old_gen {
            assert(orig.handoff_meta@.contains_key(g) <==> old_gen <= g < wgen);
        }
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert(g != old_gen);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
    };
    assert(growing_writer_valid(key, parts));
    parts
}

/// Commits a consumer head Release for `count >= 0` retired items in the growing SPSC protocol.
pub(in crate::queues) proof fn growing_commit_head<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    prior_head: HeadRight,
    value: i64,
    target: int,
    write: StoreData,
    before: ThreadView,
    after: ThreadView,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut GrowingReaderToken<R, E, V>,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        old(reader).id() == key.reader,
        old(rmeta).id() == key.reader_meta,
        !old(reader)@.taken, !old(reader)@.front_parked,
        old(reader)@.published <= target <= old(reader)@.ticket - (if old(reader)@.claimed() { 1int } else { 0int }),
        growing_spsc_valid(key, GrowingSpscParts { head: prior_head, ..parts }),
        before.contains(old(reader)@.seen),
        represents(value, 2 * target),
        write.order == Ordering::Release,
        parts.head.valid(),
        parts.head.word().loc() == key.head,
        parts.head.positions() == prior_head.positions().insert(write.timestamp, 2 * target),
        parts.head.tip() == write.timestamp,
        prior_head.tip() < write.timestamp,
        sees_latest(parts.head.word(), after, write.timestamp),
        store_release(prior_head.word(), parts.head.word(), before, after,
            value, write.timestamp, write.message_view),
    ensures
        growing_spsc_valid(key, out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            published: target, seen: after, ..old(reader)@
        }),
        final(rmeta).id() == old(rmeta).id(),
        final(rmeta)@ == (GrowingReaderMeta {
            last_head: HeadFloor {
                head: key.head, stamp: write.timestamp, position: 2 * target, seen: after,
            },
            ..old(rmeta)@
        }),
        covers_head_message(parts.head, final(rmeta)@.last_head),
{
    let ghost orig = GrowingSpscParts { head: prior_head, ..parts };
    let ghost after_head = parts.head;
    parts.reader.agree(reader);
    parts.reader_meta.agree(rmeta);
    let ghost prior_r = reader@;
    let ghost prior_rm = rmeta@;
    let ghost rgen = prior_rm.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let ghost rl = life_of(orig, rgen);
    assert(growing_life_valid(key, orig, rgen));
    assert(!(rl.hold() is Taken));
    assert(rl.consumed == prior_r.ticket - (if prior_r.claimed() { 1int } else { 0int }));
    ThreadView::contains_trans(after, before, prior_r.seen);
    ThreadView::contains_trans(after, prior_r.seen, rl.floor);
    ThreadView::contains_trans(write.message_view, before, prior_r.seen);
    ThreadView::contains_trans(write.message_view, prior_r.seen, rl.floor);
    if !prior_r.loaned() {
        ThreadView::contains_trans(after, prior_r.seen, parts.consumer_park_token@.unwrap().0);
    }
    if let Some(ft) = parts.front_republished {
        let ghost fidx = rl.key.index(ft);
        rl.all_points()[fidx].get_timestamp_monotonic(after, prior_r.seen);
    }
    let ghost new_floor = HeadFloor {
        head: key.head, stamp: write.timestamp, position: 2 * target, seen: after,
    };
    parts.reader.update(reader, ReaderProgress { published: target, seen: after, ..prior_r });
    parts.reader_meta.update(rmeta, GrowingReaderMeta { last_head: new_floor, ..prior_rm });
    retain_acquired_head(prior_head, after_head, parts.writer@.floor, value, 2 * target, write);
    if let Some(pending) = parts.writer@.pending_refresh {
        retain_acquired_head(prior_head, after_head, pending, value, 2 * target, write);
    }
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
        if let Some(ef) = parts.entry_bounds[g]@ {
            retain_acquired_head(prior_head, after_head, ef, value, 2 * target, write);
        }
        assert(parts.retired[g] == orig.retired[g]);
        assert forall |i: usize| #[trigger] parts.retired[g].contains_key(i) implies
            head_carries(after_head, parts.retired[g][i]@) by {
            assert(orig.retired[g].contains_key(i));
            let ret = parts.retired[g][i]@;
            assert(head_carries(prior_head, ret));
            assert(g == rgen);
            rl.slot_words(i);
            ThreadView::contains_trans(write.message_view, rl.floor, rl.vacated[i].seen);
            assert forall |stamp: nat| #[trigger] after_head.positions().contains_key(stamp)
                && 2 * ret.ticket < after_head.positions()[stamp]
                implies after_head.word().hist().thread_view(stamp).contains(ret.seen) by {
                if stamp == write.timestamp {
                    assert(after_head.word().hist().thread_view(stamp) == write.message_view);
                } else {
                    assert(prior_head.positions().contains_key(stamp));
                    assert(after_head.word().hist().thread_view(stamp) == prior_head.word().hist().thread_view(stamp));
                }
            };
        };
    };
    assert(parts.lives == orig.lives);
    assert(parts.entry_bounds == orig.entry_bounds);
    assert(parts.retired == orig.retired);
    assert(parts.handoff_meta == orig.handoff_meta);
    assert(parts.journal == orig.journal);
    assert(parts.pending_handoff == orig.pending_handoff);
    assert(parts.front_republished == orig.front_republished);
    assert(parts.reader_meta@.generation == rgen);
    assert(parts.writer_meta@.generation == wgen);
    assert(covers_head_message(parts.head, new_floor));
    assert(growing_writer_valid(key, parts));
    assert(growing_spsc_valid(key, parts));
    parts
}

/// Records the consumer's entry floor into `parts.entry_bounds[rgen]` when `ChunkEntry::publish_in_spsc`
/// publishes `true` on the entered chunk's entry marker.
pub(in crate::queues) proof fn growing_record_entry_bound<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>,
    tracked mut parts: GrowingSpscParts<R, E, V>,
    tracked rmeta: &GrowingReaderToken<R, E, V>,
    tracked bound_var: &mut GhostVar<Option<HeadFloor>>,
    floor: HeadFloor,
) -> (tracked out: GrowingSpscParts<R, E, V>)
    requires
        growing_spsc_valid(key, parts),
        rmeta.id() == key.reader_meta,
        bound_var.id() == rmeta@.entry_bound,
        floor == rmeta@.last_head,
        floor.position == 2 * rmeta@.life_key.first,
    ensures
        growing_spsc_valid(key, out),
        final(bound_var).id() == old(bound_var).id(),
        final(bound_var)@ == Some(floor),
{
    let ghost orig = parts;
    parts.reader_meta.agree(rmeta);
    let ghost rgen = rmeta@.generation;
    let ghost wgen = parts.writer_meta@.generation;
    let tracked mut auth = parts.entry_bounds.tracked_remove(rgen);
    auth.update(bound_var, Some(floor));
    parts.entry_bounds.tracked_insert(rgen, auth);
    assert forall |g: nat| #[trigger] parts.entry_bounds.contains_key(g) <==> rgen <= g <= wgen by {
        if g != rgen {
            assert(orig.entry_bounds.contains_key(g) <==> rgen <= g <= wgen);
        }
    };
    assert forall |g: nat| rgen <= g < wgen implies
        #[trigger] handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]) by {
        assert(handoff_meta_matches(key, orig, g, orig.handoff_meta@[g]));
        assert((g + 1) as nat != rgen);
    };
    assert forall |g: nat| rgen <= g <= wgen implies
        #[trigger] growing_life_valid(key, parts, g) by {
        assert(growing_life_valid(key, orig, g));
    };
    assert(growing_writer_valid(key, parts));
    parts
}

} // verus!
