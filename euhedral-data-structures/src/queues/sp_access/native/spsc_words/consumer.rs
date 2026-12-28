// verus: proven
//! Unified single-consumer head and queue-size word proofs for bounded and growing SPSC queues.

use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

use super::super::super::verus::{
    HeadFloor, HeadRight, ProducerTickets, head_fields, ticket_fields,
};
use crate::queues::WriterState;
use crate::queues::consumer_reader::{FrontClaim, ReaderProgress};
use crate::queues::verus::bounded_physical::live::{
    WriterProgress, assemble, live_parts_valid, writer_matches,
};
use crate::queues::verus::bounded_physical::parked::{ParkedSlot, parked_reader};
use crate::queues::verus::bounded_physical::publications::ActivePublications;
use crate::queues::verus::bounded_physical::{
    Cells, LoanedCell, PhysicalReader, agrees_with_window, cell_valid, current, pack_physical,
    physical_parts_valid,
};
use crate::queues::verus::bounded_reuse_view::{
    SlotRetirement, covers_head_message, retain_acquired_head,
};
use crate::queues::verus::bounded_spsc::{Claim, ReservedTicket, Window};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_spsc::consumer::growing_commit_head;
use crate::queues::verus::growing_spsc::{
    GrowingLifeEntry, GrowingReaderMeta, GrowingReaderToken, GrowingSpscParts, GrowingWriterMeta,
    HandoffMeta, SpscInterval, SpscKey, SpscParts, growing_spsc_valid, spsc_borrow_bounded,
    spsc_borrow_growing, spsc_bounded, spsc_growing, spsc_into_bounded, spsc_into_growing,
};
use crate::queues::verus::sp_credit::{represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms, head_fields, ticket_fields};

pub(in super::super) proof fn borrow_spsc_consumer_head<'a, R: Objective, E: Objective, V>(
    tracked spsc: &'a SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked reader: &PhysicalReader,
    before: ThreadView,
) -> (tracked out: (&'a AtomicPointsTo<i64>, Ghost<HeadRight>))
    requires
        SpscInterval::inv(key, *spsc),
        reader.id() == key.reader(),
        !reader@.parked,
        before.contains(reader@.seen),
    ensures
        out.1@.valid(),
        out.1@.word() == *out.0,
        out.0.loc() == key.head(),
        out.1@.positions()[out.1@.tip()] == 2 * reader@.published,
        sees_latest(*out.0, before, out.1@.tip()),
{
    if key.is_bounded() {
        let tracked live = spsc_borrow_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, *live);
        physical_parts_valid(bkey, live.0);
        live.0.1.1.1.0.0.agree(reader);
        let tracked head_parts = &live.0.0.0.0;
        let ghost window = Window::from_parts(live.0.0);
        Window::original_head(live.0.0);
        let ghost right = HeadRight::from_parts(*head_parts);
        assert(right == window.head);
        assert(right.word() == head_parts.0);
        right.word().get_timestamp_monotonic(before, reader@.seen);
        (&head_parts.0, Ghost(right))
    } else {
        let tracked tuple = spsc_borrow_growing(spsc, key);
        GrowingSpscParts::<R, E, V>::packed_fields(*tuple);
        tuple.1.1.1.0.0.agree(reader);
        let ghost parts = GrowingSpscParts::<R, E, V>::from_parts(*tuple);
        let tracked head_parts = &tuple.0.0;
        HeadRight::original_word(*head_parts);
        let ghost right = HeadRight::from_parts(*head_parts);
        assert(right == parts.head);
        assert(right.word() == head_parts.0);
        right.word().get_timestamp_monotonic(before, reader@.seen);
        (&head_parts.0, Ghost(right))
    }
}

pub(in super::super) open spec fn size_head<R, E, V>(
    spsc: SpscParts<R, E, V>, key: SpscKey<R, E, V>,
) -> AtomicPointsTo<i64> {
    if key is Bounded { spsc.0.unwrap().0.0.0.0.0 } else { spsc.1.unwrap().0.0.0 }
}

/// The exclusive checkout borrows the reader through the free claim. Both
/// representations store the corresponding authority beside the actual head.
#[verifier::spinoff_prover]
pub(in super::super) proof fn reserved_size_head<R: Objective, E: Objective, V>(
    tracked spsc: &SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked idle: &crate::queues::IdleSize, before: ThreadView,
    tracked claim: &crate::queues::consumer_claim::QueueClaim,
    tracked receipt: &crate::queues::consumer_reader::ReaderEnrollment,
    tracked credit: vstd::invariant::OpenInvariantCredit,
)
    requires
        SpscInterval::inv(key, *spsc),
        idle.spsc(key.reader(), key.writer()), before.contains(idle.ready),
        claim.ready(), claim.initial_reader_view().is_none(),
        idle.checkout matches Some(token) && token.valid(claim.checkout_id(), claim.release_history()),
        receipt.id() == claim.enrollment_id(), receipt.parking_id().is_none(),
        receipt@ == Some(key.reader()),
    ensures
        crate::queues::sp_access::verus::reads_position(size_head(*spsc, key), before, 2 * idle.first),
        key is Bounded ==> idle.end - idle.first <= (key->Bounded_0).window.capacity,
    opens_invariants [crate::queues::consumer_claim::claim_namespace()]
{
    let tracked token = idle.checkout.tracked_unwrap();
    ThreadView::contains_trans(before, idle.ready, token.seen());
    let ghost right;
    let tracked authority = if key.is_bounded() {
        let tracked live = spsc_borrow_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, *live);
        physical_parts_valid(bkey, live.0);
        let tracked state = idle.writer.tracked_unwrap();
        live.1.0.agree(state.borrow_writer());
        Window::packed_tickets(live.0.0);
        Window::original_head(live.0.0);
        right = HeadRight::from_parts(live.0.0.0.0);
        &live.0.1.1.1.0.0
    } else {
        let tracked tuple = spsc_borrow_growing(spsc, key);
        GrowingSpscParts::<R, E, V>::packed_fields(*tuple);
        right = HeadRight::from_parts(tuple.0.0);
        &tuple.1.1.1.0.0
    };
    claim.agree_idle_reader(token, receipt, authority, credit);
    ThreadView::contains_trans(before, token.seen(), authority@.seen);
    right.word().get_timestamp_monotonic(before, authority@.seen);
    assert(right.positions().contains_key(right.tip()));
    HeadRight::original_word(if key is Bounded { spsc.0.unwrap().0.0.0.0 } else { spsc.1.unwrap().0.0 });
    crate::queues::sp_access::verus::latest_position(right.word(), before, right.tip(), 2 * idle.first);
}

pub(in super::super) proof fn borrow_spsc_size_head<'a, R: Objective, E: Objective, V>(
    tracked spsc: &'a SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
) -> (tracked out: (&'a AtomicPointsTo<i64>, Ghost<HeadRight>))
    requires SpscInterval::inv(key, *spsc),
    ensures
        *out.0 == size_head(*spsc, key),
        out.1@.valid(),
        out.1@.word() == *out.0,
        out.0.loc() == key.head(),
{
    if key.is_bounded() {
        let tracked live = spsc_borrow_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, *live);
        physical_parts_valid(bkey, live.0);
        let tracked head_parts = &live.0.0.0.0;
        Window::original_head(live.0.0);
        let ghost right = HeadRight::from_parts(*head_parts);
        (&head_parts.0, Ghost(right))
    } else {
        let tracked tuple = spsc_borrow_growing(spsc, key);
        GrowingSpscParts::<R, E, V>::packed_fields(*tuple);
        let tracked head_parts = &tuple.0.0;
        HeadRight::original_word(*head_parts);
        let ghost right = HeadRight::from_parts(*head_parts);
        (&head_parts.0, Ghost(right))
    }
}

pub(in super::super) proof fn borrow_spsc_size_tail<'a, R: Objective, E: Objective, V>(
    tracked spsc: &'a SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked writer: Option<&WriterState>,
) -> (tracked out: (&'a AtomicPointsTo<i64>, Ghost<ProducerTickets>))
    requires
        SpscInterval::inv(key, *spsc),
        writer matches Some(w) ==> w.writer().id() == key.writer(),
    ensures
        out.1@.valid(),
        writer matches Some(w) ==> w.writer()@.tickets == out.1@,
        out.1@.tail_word() == *out.0,
        out.0.loc() == key.tail(),
{
    if key.is_bounded() {
        let tracked live = spsc_borrow_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, *live);
        physical_parts_valid(bkey, live.0);
        if let Some(state) = writer {
            live.1.0.agree(state.borrow_writer());
        }
        let tracked words = &live.0.0.0.1;
        Window::packed_tickets(live.0.0);
        ProducerTickets::packed_words(*words);
        let ghost tickets = ProducerTickets::from_parts(*words);
        (&words.0.0, Ghost(tickets))
    } else {
        let tracked tuple = spsc_borrow_growing(spsc, key);
        GrowingSpscParts::<R, E, V>::packed_fields(*tuple);
        if let Some(state) = writer {
            tuple.1.1.1.0.1.agree(state.borrow_writer());
        }
        let ghost parts = GrowingSpscParts::<R, E, V>::from_parts(*tuple);
        if tuple.0.1.0.is_some() {
            let tracked words = tuple.0.1.0.tracked_borrow();
            ProducerTickets::packed_words(*words);
            let ghost tickets = ProducerTickets::from_parts(*words);
            assert(tickets == parts.writer@.tickets);
            (&words.0.0, Ghost(tickets))
        } else {
            let tracked gt = tuple.0.1.1.tracked_borrow();
            assert(*gt == parts.writer@.tickets.tail_word());
            (gt, Ghost(parts.writer@.tickets))
        }
    }
}

#[verifier::reject_recursive_types(R)]
pub(in super::super) tracked struct BoundedHeadShell<R> {
    tracked tickets: ProducerTickets,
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

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in super::super) tracked struct GrowingHeadShell<R, E, V> {
    tracked tickets: Option<ProducerTickets>,
    tracked grow_tail: Option<AtomicPointsTo<i64>>,
    tracked lives: Map<nat, GrowingLifeEntry<R, E, V>>,
    tracked entry_bounds: Map<nat, GhostVarAuth<Option<HeadFloor>>>,
    tracked retired: Map<nat, Map<usize, Ghost<SlotRetirement>>>,
    tracked reader: GhostVarAuth<ReaderProgress>,
    tracked writer: GhostVarAuth<WriterProgress>,
    tracked writer_meta: GhostVarAuth<GrowingWriterMeta<R, E, V>>,
    tracked reader_meta: GhostVarAuth<GrowingReaderMeta<R, E, V>>,
    tracked handoff_meta: GhostVar<Map<nat, HandoffMeta<R, E, V>>>,
    tracked consumer_park_token: GhostVar<Option<(ThreadView, Option<(int, FrontClaim)>)>>,
    tracked journal: ActivePublications<R, V>,
    ghost released: nat,
    ghost front_republished: Option<int>,
    ghost pending_handoff: Option<(nat, HandoffMeta<R, E, V>)>,
}

impl<R, E, V> GrowingHeadShell<R, E, V> {
    closed spec fn with_head(self, head: HeadRight) -> GrowingSpscParts<R, E, V> {
        GrowingSpscParts {
            head,
            tickets: self.tickets,
            grow_tail: self.grow_tail,
            lives: self.lives,
            entry_bounds: self.entry_bounds,
            retired: self.retired,
            reader: self.reader,
            writer: self.writer,
            writer_meta: self.writer_meta,
            reader_meta: self.reader_meta,
            handoff_meta: self.handoff_meta,
            consumer_park_token: self.consumer_park_token,
            journal: self.journal,
            released: self.released,
            front_republished: self.front_republished,
            pending_handoff: self.pending_handoff,
        }
    }
}

type BoundedHeadTuple<R, E, V> = (
    BoundedHeadShell<R>,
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
    Ghost<ReaderProgress>,
);

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in super::super) tracked struct SpscHeadCtx<R, E, V> {
    tracked bounded: Option<BoundedHeadTuple<R, E, V>>,
    tracked growing: Option<(GrowingHeadShell<R, E, V>, Ghost<ReaderProgress>)>,
}

#[verifier::opaque]
pub(in super::super) closed spec fn head_ctx_ready<R: Objective, E: Objective, V>(
    key: SpscKey<R, E, V>,
    ctx: SpscHeadCtx<R, E, V>,
    prior_head: HeadRight,
    reader: PhysicalReader,
    rmeta: Option<GrowingReaderToken<R, E, V>>,
    before: ThreadView,
    target: int,
) -> bool {
    &&& prior_head.valid()
    &&& prior_head.word().loc() == key.head()
    &&& prior_head.positions()[prior_head.tip()] == 2 * reader@.published
    &&& sees_latest(prior_head.word(), before, prior_head.tip())
    &&& reader.id() == key.reader()
    &&& !reader@.parked && !reader@.taken && !reader@.front_parked
    &&& (key.is_bounded() ==> !reader@.loaned())
    &&& reader@.published <= target <= reader@.ticket - (if reader@.claimed() { 1int } else { 0int })
    &&& before.contains(reader@.seen)
    &&& match key {
        SpscKey::Bounded(bkey) => {
            &&& ctx.bounded.is_some()
            &&& ctx.growing.is_none()
            &&& {
                let (
                    shell, cells, Ghost(publication), authority, Ghost(loan), vacant, writer,
                    parked, journal, Ghost(prior_window), Ghost(prior_parts), Ghost(old_reader),
                ) = ctx.bounded.unwrap();
                &&& reader@ == old_reader
                &&& authority.id() == bkey.reader
                &&& authority@ == old_reader
                &&& prior_head == prior_window.head
                &&& shell.tickets == prior_window.tickets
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
                &&& prior_parts.1 == (cells, (Ghost(publication), ((authority, Ghost(loan)), vacant)))
                &&& crate::queues::verus::bounded_physical::live::LiveInterval::inv(
                    bkey, (prior_parts, (writer, (parked, journal))),
                )
            }
        }
        SpscKey::Growing(gkey) => {
            &&& ctx.bounded.is_none()
            &&& ctx.growing.is_some()
            &&& rmeta matches Some(rm) && rm.id() == gkey.reader_meta
            &&& {
                let (shell, Ghost(old_reader)) = ctx.growing.unwrap();
                &&& reader@ == old_reader
                &&& growing_spsc_valid(gkey, shell.with_head(prior_head))
                &&& shell.reader.id() == gkey.reader
                &&& shell.reader@ == old_reader
            }
        }
    }
}

pub(in super::super) proof fn take_spsc_head_word<R: Objective, E: Objective, V>(
    tracked spsc: SpscParts<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked reader: &PhysicalReader,
    tracked rmeta: Option<&GrowingReaderToken<R, E, V>>,
    before: ThreadView,
    target: int,
) -> (tracked out: (HeadRight, SpscHeadCtx<R, E, V>))
    requires
        SpscInterval::inv(key, spsc),
        reader.id() == key.reader(),
        !reader@.parked && !reader@.taken && !reader@.front_parked,
        key.is_bounded() ==> !reader@.loaned(),
        reader@.published <= target <= reader@.ticket - (if reader@.claimed() { 1int } else { 0int }),
        before.contains(reader@.seen),
        !key.is_bounded() ==> (rmeta matches Some(rm) && rm.id() == key->Growing_0.reader_meta),
    ensures
        out.0.valid(),
        out.0.word().loc() == key.head(),
        out.0.positions()[out.0.tip()] == 2 * reader@.published,
        sees_latest(out.0.word(), before, out.0.tip()),
        head_ctx_ready(key, out.1, out.0, *reader, match rmeta { Some(rm) => Some(*rm), None => None }, before, target),
{
    reveal(head_ctx_ready);
    if key.is_bounded() {
        let tracked live = spsc_into_bounded(spsc, key);
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, live);
        physical_parts_valid(bkey, live.0);
        live.0.1.1.1.0.0.agree(reader);
        assert(parked_reader(live.1.1.0).is_none());
        let ghost prior_parts = live.0;
        let ghost old_reader = reader@;
        let tracked (parts, (writer, (parked, journal))) = live;
        let tracked (words, (cells, (Ghost(publication), ((authority, Ghost(loan)), vacant)))) = parts;
        let tracked window = Window::unpack(words, bkey.window);
        let ghost prior_window = window;
        prior_window.head.word().get_timestamp_monotonic(before, old_reader.seen);
        let tracked Window {
            head, tickets, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        } = window;
        let tracked shell = BoundedHeadShell {
            tickets, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        };
        let tracked ctx = SpscHeadCtx {
            bounded: Some((
                shell, cells, Ghost(publication), authority, Ghost(loan), vacant, writer,
                parked, journal, Ghost(prior_window), Ghost(prior_parts), Ghost(old_reader),
            )),
            growing: None,
        };
        (head, ctx)
    } else {
        let tracked parts = spsc_into_growing(spsc, key);
        parts.reader.agree(reader);
        parts.reader_meta.agree(rmeta.tracked_unwrap());
        let ghost old_reader = reader@;
        let ghost prior_head = parts.head;
        prior_head.word().get_timestamp_monotonic(before, old_reader.seen);
        let tracked GrowingSpscParts {
            head, tickets, grow_tail, lives, entry_bounds, retired,
            reader: r_auth, writer: w_auth, writer_meta, reader_meta,
            handoff_meta, consumer_park_token, journal, released, front_republished, pending_handoff,
        } = parts;
        let tracked shell = GrowingHeadShell {
            tickets, grow_tail, lives, entry_bounds, retired,
            reader: r_auth, writer: w_auth, writer_meta, reader_meta,
            handoff_meta, consumer_park_token, journal, released, front_republished, pending_handoff,
        };
        assert(shell.with_head(prior_head) == parts);
        let tracked ctx = SpscHeadCtx {
            bounded: None,
            growing: Some((shell, Ghost(old_reader))),
        };
        (head, ctx)
    }
}

pub(in super::super) proof fn commit_spsc_head_word<R: Objective, E: Objective, V>(
    tracked ctx: SpscHeadCtx<R, E, V>,
    key: SpscKey<R, E, V>,
    tracked mut head: HeadRight,
    prior_head: HeadRight,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut Option<GrowingReaderToken<R, E, V>>,
    value: i64,
    target: int,
    write: StoreData,
    before: ThreadView,
    after: ThreadView,
) -> (tracked out: (SpscParts<R, E, V>, Ghost<HeadRight>, Ghost<HeadFloor>))
    requires
        head_ctx_ready(key, ctx, prior_head, *old(reader), *old(rmeta), before, target),
        represents(value, 2 * target),
        write.order == Ordering::Release,
        head.point.loc() == key.head(),
        head.logical == prior_head.logical,
        head.tip == prior_head.tip,
        store_release(prior_head.word(), head.word(), before, after, value, write.timestamp, write.message_view),
    ensures
        SpscInterval::inv(key, out.0),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            published: target, seen: after, ..old(reader)@
        }),
        !key.is_bounded() ==> (
            *old(rmeta) matches Some(orm) && *final(rmeta) matches Some(frm) && frm.id() == orm.id()
            && frm@ == (GrowingReaderMeta { last_head: out.2@, ..orm@ })
        ),
        key.is_bounded() ==> *final(rmeta) == *old(rmeta),
        out.1@.valid(),
        out.1@.word() == head.word(),
        out.1@.word().loc() == key.head(),
        out.1@.positions() == prior_head.positions().insert(write.timestamp, 2 * target),
        out.1@.positions()[out.1@.tip()] == 2 * target,
        prior_head.tip() < write.timestamp == out.1@.tip(),
        sees_latest(out.1@.word(), after, out.1@.tip()),
        out.2@ == (HeadFloor { head: key.head(), stamp: write.timestamp, position: 2 * target, seen: after }),
        covers_head_message(out.1@, out.2@),
{
    reveal(head_ctx_ready);
    let ghost position = 2 * target;
    head.record_head_release(prior_head, value, position, before, after, write);
    let ghost after_head = head;
    let ghost floor = HeadFloor { head: key.head(), stamp: write.timestamp, position, seen: after };
    if key.is_bounded() {
        let tracked (
            shell, cells, Ghost(publication), mut authority, Ghost(loan), vacant, writer,
            parked, journal, Ghost(prior_window), Ghost(prior_parts), Ghost(old_reader),
        ) = ctx.bounded.tracked_unwrap();
        let ghost bkey = key->Bounded_0;
        live_parts_valid(bkey, (prior_parts, (writer, (parked, journal))));
        physical_parts_valid(bkey, prior_parts);
        let tracked BoundedHeadShell {
            tickets, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        } = shell;
        let ghost count = (target - old_reader.published) as nat;
        assert(prior_window.first() == old_reader.ticket);
        assert(prior_window.head_ticket() == old_reader.published);
        assert(prior_window.cleared == old_reader.ticket - old_reader.published - (if old_reader.claimed() { 1int } else { 0int }));
        assert(count <= prior_window.cleared);
        let tracked mut window = Window {
            head, tickets, reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        };
        assert((Window { head: prior_head, ..window }) == prior_window);
        ThreadView::contains_trans(write.message_view, before, old_reader.seen);
        ThreadView::contains_trans(after, before, old_reader.seen);
        assert forall |i: int| #[trigger] prior_window.retired.contains_key(i)
            && 2 * prior_window.retired[i]@.ticket < position
            implies write.message_view.contains(prior_window.retired[i]@.seen) by {
            assert(old_reader.seen.contains(prior_window.retired[i]@.seen));
            ThreadView::contains_trans(write.message_view, old_reader.seen, prior_window.retired[i]@.seen);
        };
        window.commit_head(bkey.window, prior_head, write, value, count);
        authority.update(reader, ReaderProgress {
            published: target, seen: after, ..old_reader
        });
        assert(prior_parts.1.0 == cells);
        assert(loan.is_none());
        assert forall |i: usize| i < bkey.window.cells.len() implies {
            let cell = #[trigger] cells[i];
            cell_valid(bkey, i, cell, current(publication, i), reader@.seen)
        } by {
            assert(cells.contains_key(i));
            assert(cell_valid(bkey, i, prior_parts.1.0[i], current(publication, i), old_reader.seen));
        };
        assert forall |i: usize| #[trigger] publication.contains_key(i) implies
            agrees_with_window(bkey, window, cells, publication, i) by {
            assert(agrees_with_window(bkey, prior_window, cells, publication, i));
        };
        assert forall |i: usize| #[trigger] publication.contains_key(i)
            implies writer@.seen.contains(publication[i].1.message)
                || reader@.seen.contains(publication[i].1.message) by {
            if old_reader.seen.contains(publication[i].1.message) {
                ThreadView::contains_trans(after, old_reader.seen, publication[i].1.message);
            }
        };
        retain_acquired_head(prior_head, window.head, writer@.floor, value, position, write);
        if let Some(pending) = writer@.pending_refresh {
            retain_acquired_head(prior_head, window.head, pending, value, position, write);
        }
        assert(writer_matches(window, bkey.window.capacity, writer@));
        let tracked next_parts = pack_physical(bkey, window, cells, publication, authority, vacant, loan);
        let tracked spsc = spsc_bounded(bkey, assemble(bkey, next_parts, writer, parked, journal));
        (spsc, Ghost(after_head), Ghost(floor))
    } else {
        let tracked (shell, Ghost(_old_reader)) = ctx.growing.tracked_unwrap();
        let ghost gkey = key->Growing_0;
        let tracked parts = GrowingSpscParts {
            head,
            tickets: shell.tickets,
            grow_tail: shell.grow_tail,
            lives: shell.lives,
            entry_bounds: shell.entry_bounds,
            retired: shell.retired,
            reader: shell.reader,
            writer: shell.writer,
            writer_meta: shell.writer_meta,
            reader_meta: shell.reader_meta,
            handoff_meta: shell.handoff_meta,
            consumer_park_token: shell.consumer_park_token,
            journal: shell.journal,
            released: shell.released,
            front_republished: shell.front_republished,
            pending_handoff: shell.pending_handoff,
        };
        let tracked rm = rmeta.tracked_borrow_mut();
        let tracked next_parts = growing_commit_head(
            gkey, parts, prior_head, value, target, write, before, after, reader, rm,
        );
        (spsc_growing(gkey, next_parts), Ghost(after_head), Ghost(floor))
    }
}

} // verus!
