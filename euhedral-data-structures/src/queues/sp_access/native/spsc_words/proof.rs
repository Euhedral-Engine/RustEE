// verus: proven
//! Unified single-producer ticket word operations shared by bounded and growing SPSC queues.

use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

use super::super::super::verus::{
    EntryCache, HeadFloor, HeadRight, ProducerPositions, ProducerTickets, cache_fields,
    head_fields, ticket_fields,
};
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, assemble, live_parts_valid, writer_matches_key,
};
use crate::queues::verus::bounded_physical::parked::ParkedSlot;
use crate::queues::verus::bounded_physical::publications::ActivePublications;
use crate::queues::verus::bounded_physical::{
    Cells, LoanedCell, PhysicalInvariant, ReaderProgress, pack_physical, physical_parts_valid,
};
use crate::queues::verus::bounded_reuse_view::{
    SlotRetirement, after_head_acquire, covers_head_message,
};
use crate::queues::verus::bounded_spsc::{Claim, ReservedTicket, Window};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_spsc::{
    GrowingSpscParts, GrowingWriterToken, SpscInterval, SpscKey, SpscParts, growing_commit_tail,
    growing_install_credit, growing_record_head_sample, growing_spsc_valid,
    head_past_start_means_same_generation, life_of, spsc_borrow_bounded, spsc_borrow_growing,
    spsc_bounded, spsc_growing, spsc_into_bounded, spsc_into_growing,
};
use crate::queues::verus::sp_credit::{published_latest, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_relaxed, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms, head_fields, ticket_fields, cache_fields};

pub(super) open spec fn spsc_head_right<R: Objective, E: Objective, V>(
    key: SpscKey<R, E, V>,
    spsc: SpscParts<R, E, V>,
) -> HeadRight {
    if key.is_bounded() {
        HeadRight::from_parts(spsc.0.unwrap().0.0.0.0)
    } else {
        HeadRight::from_parts(spsc.1.unwrap().0.0)
    }
}

pub(super) proof fn borrow_spsc_ticket_word<'a, R: Objective, E: Objective, V, const TAIL: bool>(
    tracked spsc: &'a SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked writer: &PhysicalWriter,
    prior: ThreadView,
) -> (tracked point: &'a AtomicPointsTo<i64>)
    requires
        SpscInterval::inv(key, *spsc),
        writer.id() == key.writer(),
        !writer@.reserved,
        2 * writer@.end == writer@.tickets.positions().tail,
        prior.contains(writer@.seen),
    ensures
        ({
            let tickets = writer@.tickets;
            let stamp = if TAIL { tickets.positions().tail_stamp } else { tickets.positions().epoch_stamp };
            &&& *point == if TAIL { tickets.tail_word() } else { tickets.epoch_word() }
            &&& point.loc() == if TAIL { key.tail() } else { key.epoch() }
            &&& tickets.valid()
            &&& tickets.visible(prior)
            &&& sees_latest(*point, prior, stamp)
            &&& 2 * writer@.end <= tickets.positions().epoch
            &&& tickets.positions().tail <= tickets.positions().epoch
            &&& tickets.positions().epoch - tickets.positions().tail <= key.window_size()
            &&& tickets.positions().window == key.window_size()
            &&& tickets.positions().bounded == key.is_bounded()
            &&& (key is Bounded ==> writer_matches_key(writer@, key->Bounded_0.window))
        }),
{
    if key.is_bounded() {
        let tracked live = spsc_borrow_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, *live);
        physical_parts_valid(bkey, live.0);
        live.1.0.agree(writer);
        let tracked words = &live.0.0.0.1;
        Window::packed_tickets(live.0.0);
        ProducerTickets::packed_words(*words);
        let ghost tickets = writer@.tickets;
        assert(tickets == ProducerTickets::from_parts(*words));
        tickets.tail_word().get_timestamp_monotonic(prior, writer@.seen);
        tickets.epoch_word().get_timestamp_monotonic(prior, writer@.seen);
        let ghost window = Window::from_parts(live.0.0);
        assert(window.released == 0);
        assert(window.head_ticket() <= window.tail_ticket());
        assert(window.head.positions().contains_key(writer@.floor.stamp));
        assert(window.head.word().hist().contains_timestamp(writer@.floor.stamp));
        assert(writer@.floor.stamp <= window.head.tip());
        assert(window.head.positions()[window.head.tip()] % 2 == 0);
        assert(2 * window.head_ticket() == window.head.positions()[window.head.tip()]);
        assert(writer@.floor.position <= window.head.positions()[window.head.tip()]);
        if TAIL { &words.0.0 } else { &words.0.1 }
    } else {
        let tracked tuple = spsc_borrow_growing(spsc, key);
        let ghost gkey = key->Growing_0;
        GrowingSpscParts::<R, E, V>::packed_fields(*tuple);
        tuple.1.1.1.0.1.agree(writer);
        let ghost parts = GrowingSpscParts::<R, E, V>::from_parts(*tuple);
        let tracked words = tuple.0.1.0.tracked_borrow();
        ProducerTickets::packed_words(*words);
        let ghost tickets = writer@.tickets;
        assert(tickets == ProducerTickets::from_parts(*words));
        tickets.tail_word().get_timestamp_monotonic(prior, writer@.seen);
        tickets.epoch_word().get_timestamp_monotonic(prior, writer@.seen);
        head_past_start_means_same_generation(gkey, parts);
        if parts.writer_meta@.entered {
            assert(parts.head.positions().contains_key(writer@.floor.stamp));
            assert(parts.head.word().hist().contains_timestamp(writer@.floor.stamp));
            assert(writer@.floor.stamp <= parts.head.tip());
            assert(writer@.floor.position <= parts.head.positions()[parts.head.tip()]);
            assert(parts.head.positions()[parts.head.tip()] % 2 == 0);
            assert(parts.head.positions()[parts.head.tip()] <= 2 * writer@.end);
            assert(parts.released == 0);
            assert(tickets.positions().epoch - tickets.positions().tail <= gkey.window_size());
        } else {
            let ghost wl = life_of(parts, parts.writer_meta@.generation);
            assert(2 * wl.key.first <= tickets.positions().tail);
            assert(tickets.positions().epoch == 2 * wl.key.first + gkey.window_size());
            assert(tickets.positions().epoch - tickets.positions().tail <= gkey.window_size());
        }
        if TAIL { &words.0.0 } else { &words.0.1 }
    }
}

#[verifier::reject_recursive_types(R)]
pub(super) tracked struct BoundedWindowShell<R> {
    tracked head: HeadRight,
    tracked other_word: AtomicPointsTo<i64>,
    ghost positions: ProducerPositions,
    ghost reserved: Option<ReservedTicket>,
    ghost released: nat,
    ghost cleared: nat,
    ghost claim: Option<Claim>,
    ghost parked_claim: bool,
    ghost taken: Option<SlotRetirement>,
    ghost republished: Option<int>,
    tracked rights: Map<int, (R, Ghost<nat>)>,
    tracked retired: Map<int, Ghost<SlotRetirement>>,
}

type BoundedWordTuple<R, E, V> = (
    BoundedWindowShell<R>,
    Cells<V>,
    Ghost<Map<usize, (int, FrontMessage<V>)>>,
    GhostVarAuth<ReaderProgress>,
    Ghost<LoanedCell<V>>,
    Map<usize, E>,
    GhostVarAuth<WriterProgress>,
    ParkedSlot,
    ActivePublications<R, V>,
    Ghost<Window<R>>,
    Ghost<crate::queues::verus::bounded_physical::PhysicalParts<R, E, V>>,
    Ghost<WriterProgress>,
);

type GrowingWordTuple<R, E, V> = (
    GrowingSpscParts<R, E, V>,
    AtomicPointsTo<i64>,
    Ghost<ProducerPositions>,
    Ghost<ProducerTickets>,
    Ghost<WriterProgress>,
);

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(super) tracked struct SpscWordCtx<R, E, V> {
    tracked bounded: Option<BoundedWordTuple<R, E, V>>,
    tracked growing: Option<GrowingWordTuple<R, E, V>>,
}

#[verifier::opaque]
pub(super) closed spec fn tail_ctx_ready<R: Objective, E: Objective, V>(
    key: SpscKey<R, E, V>,
    ctx: SpscWordCtx<R, E, V>,
    writer: PhysicalWriter,
    seen: ThreadView,
    count: nat,
) -> bool {
    match key {
        SpscKey::Bounded(bkey) => {
            &&& ctx.bounded.is_some()
            &&& ctx.growing.is_none()
            &&& {
                let (
                    shell, cells, Ghost(publication), reader, Ghost(loan), vacant, authority, parked,
                    journal, Ghost(prior_window), Ghost(prior_parts), Ghost(progress),
                ) = ctx.bounded.unwrap();
                &&& writer.id() == bkey.writer
                &&& writer@ == progress
                &&& !progress.reserved
                &&& progress.tickets == prior_window.tickets
                &&& prior_window.tickets.valid()
                &&& prior_window.tickets.visible(seen)
                &&& seen.contains(progress.seen)
                &&& 0 < count <= shell.released
                &&& shell.head == prior_window.head
                &&& shell.other_word == prior_window.tickets.epoch
                &&& shell.positions == prior_window.tickets.positions
                &&& shell.reserved == prior_window.reserved
                &&& shell.released == prior_window.released
                &&& shell.cleared == prior_window.cleared
                &&& shell.claim == prior_window.claim
                &&& shell.parked_claim == prior_window.parked_claim
                &&& shell.taken == prior_window.taken
                &&& shell.republished == prior_window.republished
                &&& shell.rights == prior_window.rights
                &&& shell.retired == prior_window.retired
                &&& prior_window == Window::from_parts(prior_parts.0)
                &&& prior_parts.1 == (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant)))
                &&& crate::queues::verus::bounded_physical::live::LiveInterval::inv(
                    bkey, (prior_parts, (authority, (parked, journal))),
                )
                &&& authority.id() == bkey.writer
                &&& authority@ == progress
            }
        }
        SpscKey::Growing(gkey) => {
            &&& ctx.bounded.is_none()
            &&& ctx.growing.is_some()
            &&& {
                let (
                    parts, other_word, Ghost(positions), Ghost(prior_tickets), Ghost(progress),
                ) = ctx.growing.unwrap();
                &&& writer.id() == gkey.writer
                &&& writer@ == progress
                &&& !progress.reserved
                &&& progress.tickets == prior_tickets
                &&& parts.tickets.is_none()
                &&& other_word == prior_tickets.epoch
                &&& positions == prior_tickets.positions
                &&& prior_tickets.valid()
                &&& prior_tickets.visible(seen)
                &&& seen.contains(progress.seen)
                &&& 0 < count <= parts.released
                &&& growing_spsc_valid(gkey, GrowingSpscParts { tickets: Some(prior_tickets), ..parts })
                &&& parts.writer.id() == gkey.writer
                &&& parts.writer@ == progress
            }
        }
    }
}

pub(super) proof fn take_spsc_tail_word<R: Objective, E: Objective, V>(
    tracked spsc: SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked writer: &PhysicalWriter,
    seen: ThreadView,
    count: nat,
) -> (tracked out: (AtomicPointsTo<i64>, SpscWordCtx<R, E, V>))
    requires
        SpscInterval::inv(key, spsc),
        writer.id() == key.writer(),
        !writer@.reserved,
        seen.contains(writer@.seen),
        0 < count,
        writer@.end == writer@.tickets.positions().tail / 2 + count,
    ensures
        out.0 == writer@.tickets.tail_word(),
        out.0.loc() == key.tail(),
        writer@.tickets.valid(),
        writer@.tickets.visible(seen),
        tail_ctx_ready(key, out.1, *writer, seen, count),
{
    reveal(tail_ctx_ready);
    if key.is_bounded() {
        let tracked state = spsc_into_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, state);
        physical_parts_valid(bkey, state.0);
        state.1.0.agree(writer);
        let ghost prior_parts = state.0;
        let tracked (parts, (authority, (parked, journal))) = state;
        let tracked (words, (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant)))) = parts;
        let tracked window = Window::unpack(words, bkey.window);
        let ghost prior_window = window;
        let ghost progress = writer@;
        prior_window.tickets.tail_word().get_timestamp_monotonic(seen, progress.seen);
        prior_window.tickets.epoch_word().get_timestamp_monotonic(seen, progress.seen);
        assert(prior_window.released == count);
        let tracked Window {
            head, tickets: ProducerTickets { tail, tail_snap: _, epoch, positions },
            reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        } = window;
        let tracked shell = BoundedWindowShell {
            head, other_word: epoch, positions, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        };
        let tracked ctx = SpscWordCtx {
            bounded: Some((
                shell, cells, Ghost(publication), reader, Ghost(loan), vacant, authority, parked,
                journal, Ghost(prior_window), Ghost(prior_parts), Ghost(progress),
            )),
            growing: None,
        };
        (tail.tracked_unwrap(), ctx)
    } else {
        let tracked mut parts = spsc_into_growing(spsc, key);
        let ghost gkey = key->Growing_0;
        parts.writer.agree(writer);
        let ghost progress = writer@;
        let tracked tickets = parts.tickets.tracked_take();
        let ghost prior_tickets = tickets;
        prior_tickets.tail_word().get_timestamp_monotonic(seen, progress.seen);
        prior_tickets.epoch_word().get_timestamp_monotonic(seen, progress.seen);
        assert(parts.released == count);
        let tracked ProducerTickets { tail, tail_snap: _, epoch, positions } = tickets;
        let tracked ctx = SpscWordCtx {
            bounded: None,
            growing: Some((parts, epoch, Ghost(positions), Ghost(prior_tickets), Ghost(progress))),
        };
        (tail.tracked_unwrap(), ctx)
    }
}

pub(super) proof fn commit_spsc_tail_word<R: Objective, E: Objective, V>(
    tracked ctx: SpscWordCtx<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked tail: AtomicPointsTo<i64>,
    tracked writer: &mut PhysicalWriter,
    value: i64,
    count: nat,
    write: StoreData,
    seen: ThreadView,
    after: ThreadView,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        tail_ctx_ready(key, ctx, *old(writer), seen, count),
        old(writer)@.tickets.positions().tail + 2 * count <= old(writer)@.tickets.positions().epoch,
        represents(value, old(writer)@.tickets.positions().tail + 2 * count),
        write.order == Ordering::Release,
        store_release(old(writer)@.tickets.tail_word(), tail, seen, after, value, write.timestamp, write.message_view),
    ensures
        SpscInterval::inv(key, spsc),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            tickets: final(writer)@.tickets, seen: after, ..old(writer)@
        }),
        final(writer)@.seen.contains(final(writer)@.floor.seen),
        final(writer)@.tickets.valid(),
        final(writer)@.tickets.owns_tail(),
        final(writer)@.tickets.visible(after),
        final(writer)@.tickets.tail_word() == tail,
        final(writer)@.tickets.tail_word().loc() == key.tail(),
        final(writer)@.tickets.epoch_word() == old(writer)@.tickets.epoch_word(),
        final(writer)@.tickets.positions() == (ProducerPositions {
            tail: old(writer)@.tickets.positions().tail + 2 * count,
            tail_stamp: write.timestamp,
            ..old(writer)@.tickets.positions()
        }),
        old(writer)@.tickets.positions().tail_stamp < write.timestamp,
{
    reveal(tail_ctx_ready);
    if key.is_bounded() {
        let tracked (
            shell, cells, Ghost(publication), reader, Ghost(loan), vacant, mut authority, parked,
            journal, Ghost(prior_window), Ghost(prior_parts), Ghost(progress),
        ) = ctx.bounded.tracked_unwrap();
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, (prior_parts, (authority, (parked, journal))));
        physical_parts_valid(bkey, prior_parts);
        let tracked BoundedWindowShell {
            head, other_word: epoch, positions, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        } = shell;
        let ghost tail_snap = tail;
        let tracked mut tickets = ProducerTickets { tail: Some(tail), tail_snap, epoch, positions };
        tickets.record_tail(prior_window.tickets, seen, after, value, count, write);
        let tracked mut window = Window {
            head, tickets, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        };
        assert((Window { tickets: prior_window.tickets, ..window }) == prior_window);
        window.commit_tail(bkey.window, prior_window.tickets, write, value, count);
        let tracked next_parts = pack_physical(bkey, window, cells, publication, reader, vacant, loan);
        ThreadView::contains_trans(after, seen, progress.seen);
        ThreadView::contains_trans(after, progress.seen, progress.floor.seen);
        assert forall |i: usize| #[trigger] publication.contains_key(i)
            implies after.contains(publication[i].1.message) || reader@.seen.contains(publication[i].1.message) by {
            if progress.seen.contains(publication[i].1.message) {
                ThreadView::contains_trans(after, progress.seen, publication[i].1.message);
            }
        };
        authority.update(writer, WriterProgress {
            tickets: window.tickets, seen: after, ..progress
        });
        spsc_bounded(bkey, assemble(bkey, next_parts, authority, parked, journal))
    } else {
        let tracked (
            parts, epoch, Ghost(positions), Ghost(prior_tickets), Ghost(progress),
        ) = ctx.growing.tracked_unwrap();
        let ghost gkey = key->Growing_0;
        let ghost tail_snap = tail;
        let tracked mut tickets = ProducerTickets { tail: Some(tail), tail_snap, epoch, positions };
        tickets.record_tail(prior_tickets, seen, after, value, count, write);
        ThreadView::contains_trans(after, seen, progress.seen);
        let tracked next_parts = growing_commit_tail(
            gkey, parts, tickets, prior_tickets, count, after, writer,
        );
        spsc_growing(gkey, next_parts)
    }
}

pub(super) proof fn borrow_spsc_head_word<'a, R: Objective, E: Objective, V>(
    tracked spsc: &'a SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked writer: &PhysicalWriter,
    tracked wmeta: Option<&GrowingWriterToken<R, E, V>>,
    before: ThreadView,
) -> (tracked out: (&'a AtomicPointsTo<i64>, Ghost<HeadRight>))
    requires
        SpscInterval::inv(key, *spsc),
        writer.id() == key.writer(),
        !writer@.reserved, writer@.pending_refresh.is_none(),
        2 * writer@.end == writer@.tickets.positions().tail,
        writer@.tickets.positions().epoch == writer@.tickets.positions().tail,
        before.contains(writer@.seen),
        !key.is_bounded() ==> (wmeta matches Some(wm) && wm.id() == key->Growing_0.writer_meta && wm@.entered),
    ensures
        out.1@.valid(),
        out.1@ == spsc_head_right(key, *spsc),
        out.1@.word() == *out.0,
        out.0.loc() == key.head(),
        covers_head_message(out.1@, writer@.floor),
        before.contains(writer@.floor.seen),
        out.1@.word().get_timestamp(before) matches Some(s) && writer@.floor.stamp <= s,
        out.1@.positions()[out.1@.tip()] <= writer@.tickets.positions().tail,
{
    if key.is_bounded() {
        let tracked live = spsc_borrow_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, *live);
        physical_parts_valid(bkey, live.0);
        live.1.0.agree(writer);
        let tracked head_parts = &live.0.0.0.0;
        Window::original_head(live.0.0);
        let ghost head = HeadRight::from_parts(*head_parts);
        let ghost window = Window::from_parts(live.0.0);
        assert(head == window.head);
        assert(window.released == 0);
        assert(window.head_ticket() <= window.tail_ticket());
        assert(window.head.positions()[window.head.tip()] % 2 == 0);
        ThreadView::contains_trans(before, writer@.seen, writer@.floor.seen);
        head.word().get_timestamp_monotonic(before, writer@.floor.seen);
        (&head_parts.0, Ghost(head))
    } else {
        let tracked tuple = spsc_borrow_growing(spsc, key);
        let ghost gkey = key->Growing_0;
        GrowingSpscParts::<R, E, V>::packed_fields(*tuple);
        tuple.1.1.1.0.1.agree(writer);
        tuple.1.1.1.1.0.0.agree(wmeta.tracked_unwrap());
        let ghost parts = GrowingSpscParts::<R, E, V>::from_parts(*tuple);
        head_past_start_means_same_generation(gkey, parts);
        let tracked head_parts = &tuple.0.0;
        HeadRight::original_word(*head_parts);
        let ghost head = HeadRight::from_parts(*head_parts);
        assert(head == parts.head);
        assert(parts.head.positions()[parts.head.tip()] % 2 == 0);
        ThreadView::contains_trans(before, writer@.seen, writer@.floor.seen);
        head.word().get_timestamp_monotonic(before, writer@.floor.seen);
        (&head_parts.0, Ghost(head))
    }
}

pub(super) proof fn commit_spsc_head_sample<R: Objective, E: Objective, V>(
    tracked spsc: SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked writer: &mut PhysicalWriter,
    tracked wmeta: Option<&GrowingWriterToken<R, E, V>>,
    sampled_head: HeadRight,
    floor: HeadFloor,
) -> (tracked next_spsc: SpscParts<R, E, V>)
    requires
        SpscInterval::inv(key, spsc),
        old(writer).id() == key.writer(),
        !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
        2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
        old(writer)@.tickets.positions().epoch == old(writer)@.tickets.positions().tail,
        !key.is_bounded() ==> (wmeta matches Some(wm) && wm.id() == key->Growing_0.writer_meta && wm@.entered),
        sampled_head.valid(),
        sampled_head == spsc_head_right(key, spsc),
        covers_head_message(sampled_head, floor),
        old(writer)@.floor.position <= floor.position <= sampled_head.positions()[sampled_head.tip()],
    ensures
        SpscInterval::inv(key, next_spsc),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            pending_refresh: if floor.position > old(writer)@.floor.position {
                Some(floor)
            } else { None },
            ..old(writer)@
        }),
        sampled_head.positions()[sampled_head.tip()] <= old(writer)@.tickets.positions().tail,
{
    if key.is_bounded() {
        let tracked live = spsc_into_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, live);
        physical_parts_valid(bkey, live.0);
        live.1.0.agree(writer);
        Window::original_head(live.0.0);
        let ghost prior = writer@;
        let tracked (parts, (mut authority, (parked, journal))) = live;
        let ghost window = Window::from_parts(parts.0);
        assert(window.head == sampled_head);
        assert(window.released == 0);
        assert(window.head_ticket() <= window.tail_ticket());
        assert(window.head.positions()[window.head.tip()] % 2 == 0);
        if floor.position > prior.floor.position {
            authority.update(writer, WriterProgress {
                pending_refresh: Some(floor), ..prior
            });
        }
        spsc_bounded(bkey, assemble(bkey, parts, authority, parked, journal))
    } else {
        let tracked parts = spsc_into_growing(spsc, key);
        GrowingSpscParts::<R, E, V>::packed_fields(spsc.1.unwrap());
        let ghost gkey = key->Growing_0;
        parts.writer.agree(writer);
        parts.writer_meta.agree(wmeta.tracked_unwrap());
        assert(parts.head == sampled_head);
        let tracked next = growing_record_head_sample(gkey, parts, writer, floor);
        spsc_growing(gkey, next)
    }
}

#[verifier::opaque]
pub(super) closed spec fn epoch_ctx_ready<R: Objective, E: Objective, V>(
    key: SpscKey<R, E, V>,
    ctx: SpscWordCtx<R, E, V>,
    writer: PhysicalWriter,
    start: ThreadView,
) -> bool {
    match key {
        SpscKey::Bounded(bkey) => {
            &&& ctx.bounded.is_some()
            &&& ctx.growing.is_none()
            &&& {
                let (
                    shell, cells, Ghost(publication), reader, Ghost(loan), vacant, authority, parked,
                    journal, Ghost(prior_window), Ghost(prior_parts), Ghost(progress),
                ) = ctx.bounded.unwrap();
                &&& writer.id() == bkey.writer
                &&& writer@ == progress
                &&& progress.pending_refresh.is_some()
                &&& progress.tickets == prior_window.tickets
                &&& prior_window.tickets.valid()
                &&& prior_window.tickets.visible(start)
                &&& start.contains(progress.seen)
                &&& start.contains(progress.pending_refresh.unwrap().seen)
                &&& shell.head == prior_window.head
                &&& shell.other_word == prior_window.tickets.tail_word()
                &&& shell.positions == prior_window.tickets.positions
                &&& shell.reserved == prior_window.reserved
                &&& shell.released == prior_window.released
                &&& shell.cleared == prior_window.cleared
                &&& shell.claim == prior_window.claim
                &&& shell.parked_claim == prior_window.parked_claim
                &&& shell.taken == prior_window.taken
                &&& shell.republished == prior_window.republished
                &&& shell.rights == prior_window.rights
                &&& shell.retired == prior_window.retired
                &&& prior_window == Window::from_parts(prior_parts.0)
                &&& prior_parts.1 == (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant)))
                &&& crate::queues::verus::bounded_physical::live::LiveInterval::inv(
                    bkey, (prior_parts, (authority, (parked, journal))),
                )
                &&& authority.id() == bkey.writer
                &&& authority@ == progress
            }
        }
        SpscKey::Growing(gkey) => {
            &&& ctx.bounded.is_none()
            &&& ctx.growing.is_some()
            &&& {
                let (
                    parts, other_word, Ghost(positions), Ghost(prior_tickets), Ghost(progress),
                ) = ctx.growing.unwrap();
                &&& writer.id() == gkey.writer
                &&& writer@ == progress
                &&& progress.pending_refresh.is_some()
                &&& progress.tickets == prior_tickets
                &&& parts.tickets.is_none()
                &&& other_word == prior_tickets.tail_word()
                &&& positions == prior_tickets.positions
                &&& prior_tickets.valid()
                &&& prior_tickets.visible(start)
                &&& start.contains(progress.seen)
                &&& start.contains(progress.pending_refresh.unwrap().seen)
                &&& growing_spsc_valid(gkey, GrowingSpscParts { tickets: Some(prior_tickets), ..parts })
                &&& parts.writer.id() == gkey.writer
                &&& parts.writer@ == progress
            }
        }
    }
}

pub(super) proof fn take_spsc_epoch_word<R: Objective, E: Objective, V>(
    tracked spsc: SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked writer: &PhysicalWriter,
    start: ThreadView,
) -> (tracked out: (AtomicPointsTo<i64>, SpscWordCtx<R, E, V>))
    requires
        SpscInterval::inv(key, spsc),
        writer.id() == key.writer(),
        writer@.pending_refresh.is_some(),
        start.contains(writer@.seen),
        start.contains(writer@.pending_refresh.unwrap().seen),
    ensures
        out.0 == writer@.tickets.epoch_word(),
        out.0.loc() == key.epoch(),
        writer@.tickets.valid(),
        writer@.tickets.visible(start),
        epoch_ctx_ready(key, out.1, *writer, start),
{
    reveal(epoch_ctx_ready);
    if key.is_bounded() {
        let tracked state = spsc_into_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, state);
        physical_parts_valid(bkey, state.0);
        state.1.0.agree(writer);
        let ghost prior_parts = state.0;
        let tracked (parts, (authority, (parked, journal))) = state;
        let tracked (words, (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant)))) = parts;
        let tracked window = Window::unpack(words, bkey.window);
        let ghost prior_window = window;
        let ghost progress = writer@;
        prior_window.tickets.tail_word().get_timestamp_monotonic(start, progress.seen);
        prior_window.tickets.epoch_word().get_timestamp_monotonic(start, progress.seen);
        let tracked Window {
            head, tickets: ProducerTickets { tail, tail_snap: _, epoch, positions },
            reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        } = window;
        let tracked shell = BoundedWindowShell {
            head, other_word: tail.tracked_unwrap(), positions, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        };
        let tracked ctx = SpscWordCtx {
            bounded: Some((
                shell, cells, Ghost(publication), reader, Ghost(loan), vacant, authority, parked,
                journal, Ghost(prior_window), Ghost(prior_parts), Ghost(progress),
            )),
            growing: None,
        };
        (epoch, ctx)
    } else {
        let tracked mut parts = spsc_into_growing(spsc, key);
        let ghost gkey = key->Growing_0;
        parts.writer.agree(writer);
        let ghost progress = writer@;
        let tracked tickets = parts.tickets.tracked_take();
        let ghost prior_tickets = tickets;
        prior_tickets.tail_word().get_timestamp_monotonic(start, progress.seen);
        prior_tickets.epoch_word().get_timestamp_monotonic(start, progress.seen);
        let tracked ProducerTickets { tail, tail_snap: _, epoch, positions } = tickets;
        let tracked ctx = SpscWordCtx {
            bounded: None,
            growing: Some((parts, tail.tracked_unwrap(), Ghost(positions), Ghost(prior_tickets), Ghost(progress))),
        };
        (epoch, ctx)
    }
}

proof fn commit_bounded_epoch_word<R: Objective, E: Objective, V>(
    bkey: crate::queues::verus::bounded_physical::PhysicalKey<R, E, V>,
    tracked shell: BoundedWindowShell<R>,
    tracked cells: Cells<V>,
    publication: Map<usize, (int, FrontMessage<V>)>,
    tracked reader: GhostVarAuth<ReaderProgress>,
    loan: LoanedCell<V>,
    tracked vacant: Map<usize, E>,
    tracked mut authority: GhostVarAuth<WriterProgress>,
    tracked parked: ParkedSlot,
    tracked journal: ActivePublications<R, V>,
    prior_window: Window<R>,
    prior_parts: crate::queues::verus::bounded_physical::PhysicalParts<R, E, V>,
    progress: WriterProgress,
    tracked epoch: AtomicPointsTo<i64>,
    tracked writer: &mut PhysicalWriter,
    value: i64,
    write: StoreData,
    start: ThreadView,
    after: ThreadView,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        old(writer).id() == bkey.writer,
        old(writer)@ == progress,
        progress.pending_refresh.is_some(),
        progress.tickets == prior_window.tickets,
        shell.head == prior_window.head,
        shell.other_word == prior_window.tickets.tail_word(),
        shell.positions == prior_window.tickets.positions,
        shell.reserved == prior_window.reserved,
        shell.released == prior_window.released,
        shell.cleared == prior_window.cleared,
        shell.claim == prior_window.claim,
        shell.parked_claim == prior_window.parked_claim,
        shell.taken == prior_window.taken,
        shell.republished == prior_window.republished,
        shell.rights == prior_window.rights,
        shell.retired == prior_window.retired,
        prior_window.tickets.valid(),
        prior_window.tickets.visible(start),
        start.contains(progress.seen),
        start.contains(progress.pending_refresh.unwrap().seen),
        prior_window == Window::from_parts(prior_parts.0),
        prior_parts.1 == (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant))),
        crate::queues::verus::bounded_physical::live::LiveInterval::inv(
            bkey, (prior_parts, (authority, (parked, journal))),
        ),
        authority.id() == bkey.writer,
        authority@ == progress,
        represents(value, progress.pending_refresh.unwrap().position + 2 * bkey.window.capacity),
        write.order == Ordering::Relaxed,
        store_relaxed(prior_window.tickets.epoch_word(), epoch, start, after, value, write.timestamp, write.message_view),
    ensures
        SpscInterval::inv(SpscKey::Bounded(bkey), spsc),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            tickets: final(writer)@.tickets,
            seen: after,
            floor: progress.pending_refresh.unwrap(),
            pending_refresh: None,
            ..progress
        }),
        final(writer)@.tickets.valid(),
        final(writer)@.tickets.owns_tail(),
        final(writer)@.tickets.visible(after),
        final(writer)@.tickets.epoch_word() == epoch,
        final(writer)@.tickets.epoch_word().loc() == bkey.window.epoch,
        final(writer)@.tickets.tail_word() == prior_window.tickets.tail_word(),
        final(writer)@.tickets.positions() == (ProducerPositions {
            epoch: final(writer)@.floor.position + 2 * bkey.window.capacity,
            epoch_stamp: write.timestamp,
            ..prior_window.tickets.positions()
        }),
        prior_window.tickets.positions().epoch_stamp < write.timestamp,
{
    let ghost floor = progress.pending_refresh.unwrap();
    live_parts_valid(bkey, (prior_parts, (authority, (parked, journal))));
    physical_parts_valid(bkey, prior_parts);
    let tracked BoundedWindowShell {
        head, other_word: tail, positions, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
    } = shell;
    published_latest(prior_window.tickets.epoch_word(), epoch, start, after,
        value, prior_window.tickets.positions().epoch_stamp, write);
    prior_window.tickets.tail_word().get_timestamp_monotonic(after, start);
    let ghost tail_snap = tail;
    let tracked tickets = ProducerTickets {
        tail: Some(tail), tail_snap, epoch,
        positions: ProducerPositions {
            epoch: floor.position + 2 * bkey.window.capacity,
            epoch_stamp: write.timestamp,
            ..positions
        },
    };
    let tracked window = Window {
        head, tickets, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
    };
    assert(window.head.positions().contains_key(floor.stamp));
    assert(window.head.word().hist().contains_timestamp(floor.stamp));
    assert(floor.stamp <= window.head.tip());
    assert(floor.position <= window.head.positions()[window.head.tip()]);
    assert(window.tickets.valid());
    assert(window.tickets.visible(after));
    assert(window.valid(bkey.window));
    let tracked next_parts = pack_physical(bkey, window, cells, publication, reader, vacant, loan);
    ThreadView::contains_trans(after, start, progress.seen);
    ThreadView::contains_trans(after, start, floor.seen);
    assert forall |i: usize| #[trigger] publication.contains_key(i)
        implies after.contains(publication[i].1.message) || reader@.seen.contains(publication[i].1.message) by {
        if progress.seen.contains(publication[i].1.message) {
            ThreadView::contains_trans(after, progress.seen, publication[i].1.message);
        }
    };
    authority.update(writer, WriterProgress {
        tickets: window.tickets, seen: after, floor, pending_refresh: None, ..progress
    });
    spsc_bounded(bkey, assemble(bkey, next_parts, authority, parked, journal))
}

proof fn commit_growing_epoch_word<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<R, V>,
    tracked parts: GrowingSpscParts<R, E, V>,
    tracked tail: AtomicPointsTo<i64>,
    positions: ProducerPositions,
    prior_tickets: ProducerTickets,
    progress: WriterProgress,
    tracked epoch: AtomicPointsTo<i64>,
    tracked writer: &mut PhysicalWriter,
    value: i64,
    write: StoreData,
    start: ThreadView,
    after: ThreadView,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        old(writer).id() == gkey.writer,
        old(writer)@ == progress,
        progress.pending_refresh.is_some(),
        progress.tickets == prior_tickets,
        parts.tickets.is_none(),
        tail == prior_tickets.tail_word(),
        positions == prior_tickets.positions,
        prior_tickets.valid(),
        prior_tickets.visible(start),
        start.contains(progress.seen),
        start.contains(progress.pending_refresh.unwrap().seen),
        growing_spsc_valid(gkey, GrowingSpscParts { tickets: Some(prior_tickets), ..parts }),
        parts.writer.id() == gkey.writer,
        parts.writer@ == progress,
        represents(value, progress.pending_refresh.unwrap().position + gkey.window_size()),
        write.order == Ordering::Relaxed,
        store_relaxed(prior_tickets.epoch_word(), epoch, start, after, value, write.timestamp, write.message_view),
    ensures
        SpscInterval::inv(SpscKey::Growing(gkey), spsc),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            tickets: final(writer)@.tickets,
            seen: after,
            floor: progress.pending_refresh.unwrap(),
            pending_refresh: None,
            ..progress
        }),
        final(writer)@.tickets.valid(),
        final(writer)@.tickets.owns_tail(),
        final(writer)@.tickets.visible(after),
        final(writer)@.tickets.epoch_word() == epoch,
        final(writer)@.tickets.epoch_word().loc() == gkey.epoch,
        final(writer)@.tickets.tail_word() == prior_tickets.tail_word(),
        final(writer)@.tickets.positions() == (ProducerPositions {
            epoch: final(writer)@.floor.position + gkey.window_size(),
            epoch_stamp: write.timestamp,
            ..prior_tickets.positions()
        }),
        prior_tickets.positions().epoch_stamp < write.timestamp,
{
    let ghost floor = progress.pending_refresh.unwrap();
    published_latest(prior_tickets.epoch_word(), epoch, start, after,
        value, prior_tickets.positions().epoch_stamp, write);
    prior_tickets.tail_word().get_timestamp_monotonic(after, start);
    let ghost tail_snap = tail;
    let tracked tickets = ProducerTickets {
        tail: Some(tail), tail_snap, epoch,
        positions: ProducerPositions {
            epoch: floor.position + gkey.window_size(),
            epoch_stamp: write.timestamp,
            ..positions
        },
    };
    ThreadView::contains_trans(after, start, progress.seen);
    ThreadView::contains_trans(after, start, floor.seen);
    assert(tickets.valid());
    assert(tickets.visible(after));
    let tracked next_parts = growing_install_credit(
        gkey, parts, tickets, prior_tickets, after, writer,
    );
    spsc_growing(gkey, next_parts)
}

pub(super) proof fn commit_spsc_epoch_word<R: Objective, E: Objective, V>(
    tracked ctx: SpscWordCtx<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked epoch: AtomicPointsTo<i64>,
    tracked writer: &mut PhysicalWriter,
    value: i64,
    write: StoreData,
    start: ThreadView,
    after: ThreadView,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        epoch_ctx_ready(key, ctx, *old(writer), start),
        represents(value, old(writer)@.pending_refresh.unwrap().position + key.window_size()),
        write.order == Ordering::Relaxed,
        store_relaxed(old(writer)@.tickets.epoch_word(), epoch, start, after, value, write.timestamp, write.message_view),
    ensures
        SpscInterval::inv(key, spsc),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            tickets: final(writer)@.tickets,
            seen: after,
            floor: old(writer)@.pending_refresh.unwrap(),
            pending_refresh: None,
            ..old(writer)@
        }),
        final(writer)@.tickets.valid(),
        final(writer)@.tickets.owns_tail(),
        final(writer)@.tickets.visible(after),
        final(writer)@.tickets.epoch_word() == epoch,
        final(writer)@.tickets.epoch_word().loc() == key.epoch(),
        final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
        final(writer)@.tickets.positions() == (ProducerPositions {
            epoch: final(writer)@.floor.position + key.window_size(),
            epoch_stamp: write.timestamp,
            ..old(writer)@.tickets.positions()
        }),
        old(writer)@.tickets.positions().epoch_stamp < write.timestamp,
{
    reveal(epoch_ctx_ready);
    if key.is_bounded() {
        let tracked (
            shell, cells, Ghost(publication), reader, Ghost(loan), vacant, authority, parked,
            journal, Ghost(prior_window), Ghost(prior_parts), Ghost(progress),
        ) = ctx.bounded.tracked_unwrap();
        commit_bounded_epoch_word(
            key->Bounded_0, shell, cells, publication, reader, loan, vacant,
            authority, parked, journal, prior_window, prior_parts, progress,
            epoch, writer, value, write, start, after,
        )
    } else {
        let tracked (
            parts, tail, Ghost(positions), Ghost(prior_tickets), Ghost(progress),
        ) = ctx.growing.tracked_unwrap();
        commit_growing_epoch_word(
            key->Growing_0, parts, tail, positions, prior_tickets, progress,
            epoch, writer, value, write, start, after,
        )
    }
}

} // verus!
