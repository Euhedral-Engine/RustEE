// verus: proven
//! Unified single-producer slot publication and growth-link operations across slot layouts.

#[cfg(verus_keep_ghost)]
mod types;

use super::boxed_storage::link_types::{LinkPublication, ReleasedSuccessor, StagedLink};
use super::boxed_storage::spsc_ops_types::{
    SpscEnqueued, SpscEntryBound, SpscLife, SpscLinkRight, SpscRegistry, SpscRoleFlag,
    SpscRoleRight, SpscShared, SpscTicketInstance, SpscWriter, SpscWriterToken,
};
#[cfg(verus_keep_ghost)]
use super::compact_allocation::{compact_payload_word, compact_vacant_to_life_parts};
#[cfg(verus_keep_ghost)]
use super::compact_payload::pack_release;
#[cfg(verus_keep_ghost)]
use super::compact_payload::physical::{
    PublicationParts as CompactRecord, packed_item, records as compact_records,
};
use super::empty_slots::sealed;
#[cfg(verus_keep_ghost)]
use super::empty_slots::sealed::physical_cells;
#[cfg(verus_keep_ghost)]
use super::empty_slots::{
    expose_compact_protocol_registry, expose_compact_vacancy_spec, expose_tagged_protocol_registry,
    expose_tagged_vacancy_spec,
};
#[cfg(verus_keep_ghost)]
use super::link_clear::{
    LinkWord, expose_compact_link_constants, expose_compact_link_words,
    expose_tagged_link_constants, expose_tagged_link_words,
};
use super::slot_link::returned;
#[cfg(verus_keep_ghost)]
use super::successor::verus::published_link;
#[cfg(verus_keep_ghost)]
use super::tagged_allocation::{
    tagged_payload_word, tagged_vacancy, tagged_vacancy_later, tagged_vacant_to_life_parts,
    take_tagged_vacancy,
};
#[cfg(verus_keep_ghost)]
use super::tagged_payload::PublishedValue;
#[cfg(verus_keep_ghost)]
use super::tagged_payload::physical::{
    PublicationParts as TaggedRecord, Vacancy as TaggedVacancy, records as tagged_records,
};
use super::{CompactPointer, LINK, LINK_ADDRESS, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{EMPTY, FULL};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ClaimedHistory;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    LiveInterval, LiveParts, WriterProgress, assemble, live_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::parked::ParkedSlot;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::publications::{ActivePublications, record_released};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::rear::{
    checked_rear_is_writable, lend_rear_vacancy_spsc, reserve_writable_spsc,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    Cells, LoanedCell, PhysicalKey, ReaderProgress, all_cells, distinct_slots, finish_release,
    frame_replace, physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::{BoundedKey, RearReservation, Window, WindowParts};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{FrontMessage, front_history};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::{Life, seen_at};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    GrowingWriterMeta, GrowingWriterToken, SpscParts, growing_claim_slot, growing_life_valid,
    growing_link_and_advance, growing_publish_slot, spsc_bounded, spsc_growing, spsc_into_bounded,
    spsc_into_growing,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::Publication;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, group_view_history, store_release};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{Objective, ThreadView, ViewAt, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use types::{BoundedCommitCtx, GrowingCommitCtx};
#[cfg(verus_keep_ghost)]
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) open spec fn spsc_publish_ready<T, S: SpscSlotSpec<T>>(
    slot: &S,
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    writer: SpscWriter,
    wmeta: Option<SpscWriterToken<S>>,
    instance: Option<SpscTicketInstance>,
    role: SpscRoleRight,
    view: ThreadView,
    slots: Seq<S>,
    producer_flag: SpscRoleFlag,
) -> bool {
    &&& shared.spsc_key().registry() == Some(registry.id())
    &&& writer.id() == shared.spsc_key().writer()
    &&& !writer@.reserved
    &&& 2 * writer@.end < writer@.tickets.positions().epoch
    &&& role.matches(&producer_flag)
    &&& view.contains(role.required_view())
    &&& view.contains(writer@.seen)
    &&& slots.len() == shared.spsc_key().slots()
    &&& 0 < slots.len() <= usize::MAX
    &&& 0 <= writer@.end % (slots.len() as int) < slots.len()
    &&& *slot == slots[writer@.end % (slots.len() as int)]
    &&& if shared.is_bounded() {
        let key = shared.constant();
        &&& S::spsc_bounded_key_typed(key, slots)
        &&& view.contains(key.initial)
        &&& wmeta.is_none()
        &&& instance.is_none()
    } else {
        let gkey = shared.growing_key();
        &&& wmeta matches Some(wm) && {
            &&& wm.id() == gkey.writer_meta
            &&& !wm@.growing && wm@.in_flight.is_none()
            &&& instance == Some(wm@.instance)
            &&& wm@.life_key.cells == physical_cells(slots, |s: S| s.link_location())
            &&& wm@.life_key.vacant == S::spsc_vacant(slots)
            &&& wm@.life_key.records == S::spsc_records(slots)
            &&& wm@.life_key.link_records == S::spsc_link_records(slots)
        }
        &&& gkey.vacancy == S::link_vacancy()
        &&& gkey.payload == S::spsc_payload_word()
        &&& gkey.link == S::spsc_link_word()
    }
}

pub(in crate::queues) open spec fn spsc_publish_done<T, S: SpscSlotSpec<T>>(
    slot: &S,
    value: T,
    registry: &SpscRegistry,
    old_writer: SpscWriter,
    new_writer: SpscWriter,
    old_wmeta: Option<SpscWriterToken<S>>,
    new_wmeta: Option<SpscWriterToken<S>>,
    role: SpscRoleRight,
    returned_role: SpscRoleRight,
    enqueued: SpscEnqueued<S>,
    old_view: ThreadView,
    new_view: ThreadView,
) -> bool {
    &&& new_writer.id() == old_writer.id()
    &&& new_writer@ == (WriterProgress {
        end: old_writer@.end + 1,
        reserved: false,
        seen: new_view,
        ..old_writer@
    })
    &&& new_wmeta.is_some() == old_wmeta.is_some()
    &&& (old_wmeta matches Some(ow) ==> new_wmeta matches Some(nw) && nw.id() == ow.id() && nw@ == ow@)
    &&& new_view.contains(old_view)
    &&& returned_role == role
    &&& enqueued.registry() == registry.id()
    &&& enqueued.record().ticket == old_writer@.end
    &&& enqueued.record().cell == slot.link_location()
    &&& S::item(enqueued.record().payload) == value
}

pub(in crate::queues) open spec fn spsc_link_ready<T, S: SpscSlotSpec<T>, C>(
    slot: &S,
    shared: &SpscShared<S>,
    writer: SpscWriter,
    wmeta: SpscWriterToken<S>,
    instance: SpscTicketInstance,
    right: SpscLinkRight,
    staged: StagedLink<C>,
    successor: AtomicPointsTo<*mut C>,
    next_life: SpscLife<S>,
    next_bound: SpscEntryBound,
    view: ThreadView,
    slots: Seq<S>,
) -> bool {
    let gkey = shared.growing_key();
    &&& !shared.is_bounded()
    &&& writer.id() == gkey.writer
    &&& wmeta.id() == gkey.writer_meta
    &&& instance == wmeta@.instance
    &&& writer@.reserved && wmeta@.growing
    &&& wmeta@.life_key.first < writer@.end
    &&& right.position == writer@.end
    &&& right.ticket.instance_id() == wmeta@.life_key.registry
    &&& view.contains(writer@.seen)
    &&& view.contains(right.mark@.seen)
    &&& view.contains(right.mark@.granted)
    &&& view.contains(staged.write().cell.stored_at())
    &&& view.contains(next_life.key.initial)
    &&& slots.len() == gkey.slots
    &&& 0 < slots.len() <= usize::MAX
    &&& 0 <= writer@.end % (slots.len() as int) < slots.len()
    &&& *slot == slots[writer@.end % (slots.len() as int)]
    &&& slot.link_location() == staged.write().slot
    &&& staged.write().cell.matches(successor)
    &&& staged.source().is_some() ==> staged.write().activation == staged.source().unwrap().2.positions().pending
    &&& wmeta@.life_key.cells == physical_cells(slots, |s: S| s.link_location())
    &&& wmeta@.life_key.vacant == S::spsc_vacant(slots)
    &&& wmeta@.life_key.records == S::spsc_records(slots)
    &&& wmeta@.life_key.link_records == S::spsc_link_records(slots)
    &&& gkey.vacancy == S::link_vacancy()
    &&& gkey.payload == S::spsc_payload_word()
    &&& gkey.link == S::spsc_link_word()
    &&& next_life.valid()
    &&& next_life.key.slots() == gkey.slots as int
    &&& next_life.key.empty == gkey.vacancy
    &&& next_life.key.full == gkey.payload
    &&& next_life.key.link == gkey.link
    &&& next_life.key.first == writer@.end
    &&& next_life.consumed == writer@.end
    &&& next_life.end == writer@.end
    &&& next_life.frozen.is_none()
    &&& next_life.records == Map::<int, Option<S::Record>>::empty()
    &&& (forall |i: usize| i < gkey.slots && #[trigger] next_life.vacated.contains_key(i) ==>
        next_life.vacated[i].ticket < next_life.key.first)
    &&& next_bound@.is_none()
}

#[cfg(verus_keep_ghost)]
#[verifier::opaque]
spec fn bounded_ctx_ready<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    ctx: BoundedCommitCtx<R, E, V>,
    prior: AtomicPointsTo<V>,
    writer: WriterProgress,
    before: ThreadView,
    init_view: ThreadView,
    role: SpscRoleRight,
) -> bool {
    let (words, cells, publication, consumer, Ghost(loan), vacant, authority, parked, journal, rear, empty, Ghost(reserved_cells)) = ctx;
    let idx = key.index(writer.end);
    let prior_cells = cells.insert(idx, (prior, empty));
    let prior_parts = (words, (prior_cells, (publication, ((consumer, Ghost(loan)), vacant))));
    &&& 0 <= idx < key.window.cells.len()
    &&& authority.id() == key.writer
    &&& authority@ == writer
    &&& writer.reserved
    &&& writer.pending_refresh.is_none()
    &&& 2 * writer.end < writer.tickets.positions().epoch
    &&& !cells.contains_key(idx)
    &&& prior_cells == reserved_cells
    &&& (loan matches Some((front, _)) ==> front != idx)
    &&& LiveInterval::inv(key, (prior_parts, (authority, (parked, journal))))
    &&& rear.matches(key.window, writer.end)
    &&& rear.role() == role
    &&& prior.loc() == key.window.cells[idx as int]
    &&& prior.hist().get_value(empty@.0) == Some(key.vacancy)
    &&& crate::queues::verus::sp_credit::sees_latest(prior, before, empty@.0)
    &&& before.contains(empty@.1)
    &&& before.contains(key.initial)
    &&& before.contains(init_view)
    &&& init_view.contains(writer.seen)
}

/// Factored proof helper that commits a bounded Release store back into the unified SPSC invariant.
proof fn bounded_publish_commit<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked ctx: BoundedCommitCtx<R, E, V>,
    tracked point: AtomicPointsTo<V>,
    prior: AtomicPointsTo<V>,
    tracked record: R,
    word: V,
    release: StoreData,
    before: ThreadView,
    after: ThreadView,
    init_view: ThreadView,
    role: SpscRoleRight,
    tracked writer: &mut SpscWriter,
    tracked registry: &SpscRegistry,
) -> (tracked out: (SpscParts<R, E, V>, SpscRoleRight, crate::queues::verus::publication_registry::EnqueuedPublication<R, V>))
    requires
        key.registry == Some(registry.id()),
        old(writer).id() == key.writer,
        bounded_ctx_ready(key, ctx, prior, old(writer)@, before, init_view, role),
        (key.payload)(word),
        word != key.vacancy,
        release.order == Ordering::Release,
        store_release(prior, point, before, after, word, release.timestamp, release.message_view),
        (key.records)(key.index(old(writer)@.end), record, point,
            FrontMessage { stamp: release.timestamp, word, message: release.message_view }),
    ensures
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Bounded(key), out.0,
        ),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            end: old(writer)@.end + 1, reserved: false, seen: after, ..old(writer)@
        }),
        out.1 == role,
        out.2.registry() == registry.id(),
        out.2.record() == (Publication {
            ticket: old(writer)@.end,
            cell: key.window.cells[key.index(old(writer)@.end) as int],
            message: FrontMessage { stamp: release.timestamp, word, message: release.message_view },
            payload: record,
        }),
{
    reveal(bounded_ctx_ready);
    let ghost progress = writer@;
    let ghost idx = key.index(progress.end);
    let ghost message = FrontMessage { stamp: release.timestamp, word, message: release.message_view };
    let tracked (
        words, mut cells, publication, consumer, Ghost(loan), vacant,
        mut authority, parked, journal, rear, empty, Ghost(reserved_cells),
    ) = ctx;
    let ghost orig_live = ((words, (reserved_cells, (publication, ((consumer, Ghost(loan)), vacant)))), (authority, (parked, journal)));
    live_parts_valid(key, orig_live);
    physical_parts_valid(key, orig_live.0);
    published_latest(prior, point, before, after, word, empty@.0, release);
    let ghost prior_cells = cells.insert(idx, (prior, empty));
    frame_replace(cells, loan, idx, (prior, empty), (point, empty));
    assert(prior_cells =~= reserved_cells);
    cells.tracked_insert(idx, (point, empty));
    assert(cells.insert(idx, (prior, empty)) =~= prior_cells);
    assert(all_cells(cells, loan).insert(idx, (prior, empty)) == all_cells(reserved_cells, loan));
    let tracked parts = (words, (cells, (publication, ((consumer, Ghost(loan)), vacant))));
    let ghost prior_parts = parts;
    let tracked (next, role_out) = finish_release(
        key, parts, rear, record, prior, word, release, before, after,
    );
    let ghost pub_rec = Publication {
        ticket: progress.end, cell: key.window.cells[idx as int], message, payload: record,
    };
    let tracked (journal, receipt) = record_released(
        key, prior_parts, next, journal, registry, key.registry.unwrap(), pub_rec,
    );
    physical_parts_valid(key, next);
    ThreadView::contains_trans(before, init_view, progress.seen);
    ThreadView::contains_trans(after, before, init_view);
    ThreadView::contains_trans(after, init_view, progress.seen);
    progress.tickets.tail_word().get_timestamp_monotonic(after, progress.seen);
    progress.tickets.epoch_word().get_timestamp_monotonic(after, progress.seen);
    authority.update(writer, WriterProgress {
        end: progress.end + 1, reserved: false, seen: after, ..progress
    });
    assert forall |j: usize| #[trigger] next.1.1.0@.contains_key(j)
        implies writer@.seen.contains(next.1.1.0@[j].1.message) by {
        if j != idx {
            assert(publication@.contains_key(j));
            ThreadView::contains_trans(before, progress.seen, publication@[j].1.message);
            ThreadView::contains_trans(after, before, publication@[j].1.message);
        }
    };
    (spsc_bounded(key, assemble(key, next, authority, parked, journal)), role_out, receipt)
}

/// Extracts the rear slot's atomic word after a prior `lend_rear_vacancy_spsc` reservation.
proof fn bounded_extract_after_reserve<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked writer: &SpscWriter,
    tracked rear: RearReservation,
    before: ThreadView,
    init_view: ThreadView,
) -> (tracked out: (AtomicPointsTo<V>, BoundedCommitCtx<R, E, V>))
    requires
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Bounded(key), spsc,
        ),
        writer.id() == key.writer,
        writer@.reserved,
        2 * writer@.end < writer@.tickets.positions().epoch,
        rear.matches(key.window, writer@.end),
        before.contains(init_view),
        init_view.contains(key.initial),
        init_view.contains(writer@.seen),
    ensures
        bounded_ctx_ready(key, out.1, out.0, writer@, before, init_view, rear.role()),
        out.0.loc() == key.window.cells[key.index(writer@.end) as int],
{
    reveal(bounded_ctx_ready);
    let tracked live = spsc_into_bounded(spsc, crate::queues::verus::growing_spsc::SpscKey::Bounded(key));
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    live.1.0.agree(writer);
    let tracked (parts, (authority, (parked, journal))) = live;
    ThreadView::contains_trans(before, init_view, key.initial);
    ThreadView::contains_trans(before, init_view, writer@.seen);
    checked_rear_is_writable(key, parts, rear, writer@.floor, before);
    let ghost idx = key.index(writer@.end);
    let ghost reserved_cells = parts.1.0;
    let tracked (words, (mut cells, (publication, ((consumer, Ghost(loan)), vacant)))) = parts;
    let ghost window = Window::from_parts(words);
    if let Some((front, _)) = loan {
        distinct_slots(key, window.first() - 1, window.end());
        assert(front != idx);
    }
    let tracked (point, empty) = cells.tracked_remove(idx);
    assert(cells.insert(idx, (point, empty)) =~= reserved_cells);
    let ghost rebuilt_parts = (words, (cells.insert(idx, (point, empty)), (publication, ((consumer, Ghost(loan)), vacant))));
    assert(rebuilt_parts == parts);
    assert((rebuilt_parts, (authority, (parked, journal))) == live);
    (point, (
        words, cells, publication, consumer, Ghost(loan), vacant,
        authority, parked, journal, rear, empty, Ghost(reserved_cells),
    ))
}

/// Reserves and extracts the rear slot's atomic word in one atomic step for compact pointer slots.
proof fn bounded_reserve_and_extract<R: Objective, E: Objective, V>(
    producer_flag: SpscRoleFlag,
    key: PhysicalKey<R, E, V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked writer: &mut SpscWriter,
    tracked role: SpscRoleRight,
    before: ThreadView,
    init_view: ThreadView,
) -> (tracked out: (AtomicPointsTo<V>, BoundedCommitCtx<R, E, V>))
    requires
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Bounded(key), spsc,
        ),
        old(writer).id() == key.writer,
        !old(writer)@.reserved,
        2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
        role.matches(&producer_flag),
        before.contains(init_view),
        init_view.contains(key.initial),
        init_view.contains(old(writer)@.seen),
        init_view.contains(role.required_view()),
    ensures
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        bounded_ctx_ready(key, out.1, out.0, final(writer)@, before, init_view, role),
        out.0.loc() == key.window.cells[key.index(old(writer)@.end) as int],
{
    let tracked live = spsc_into_bounded(spsc, crate::queues::verus::growing_spsc::SpscKey::Bounded(key));
    ThreadView::contains_trans(before, init_view, key.initial);
    ThreadView::contains_trans(before, init_view, writer@.seen);
    ThreadView::contains_trans(before, init_view, role.required_view());
    let tracked (reserved, rear, _vac, _) =
        lend_rear_vacancy_spsc(producer_flag, key, live, writer, before, role);
    bounded_extract_after_reserve(key, spsc_bounded(key, reserved), writer, rear, before, init_view)
}

#[cfg(verus_keep_ghost)]
#[verifier::opaque]
spec fn growing_ctx_ready<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<V>,
    ctx: GrowingCommitCtx<R, E, V>,
    prior: AtomicPointsTo<V>,
    writer: WriterProgress,
    wmeta: GrowingWriterMeta<R, E, V>,
    for_link: bool,
) -> bool {
    let (parts, wl, Ghost(before_wl_parts), Ghost(before_wl)) = ctx;
    let idx = (writer.end % (gkey.slots as int)) as usize;
    &&& idx < gkey.slots
    &&& writer.reserved
    &&& (if for_link {
        wmeta.growing && wmeta.life_key.first < writer.end && before_wl.frozen == Some(writer.end)
    } else {
        !wmeta.growing && wmeta.in_flight == Some(writer.end)
    })
    &&& before_wl.key == wmeta.life_key
    &&& before_wl.instance == wmeta.instance
    &&& before_wl.key.index(writer.end) == idx
    &&& before_wl.points.contains_key(idx)
    &&& prior == before_wl.points[idx]
    &&& prior.loc() == wmeta.life_key.cells[idx as int]
    &&& !parts.lives.contains_key(wmeta.generation)
    &&& Life::from_parts(before_wl_parts) == before_wl
    &&& crate::queues::verus::growing_spsc::growing_spsc_valid(
        gkey,
        crate::queues::verus::growing_spsc::GrowingSpscParts {
            lives: parts.lives.insert(wmeta.generation, (before_wl_parts, Ghost(before_wl.instance))),
            ..parts
        },
    )
    &&& wl.without_word(before_wl, idx)
}

/// Extracts the active slot's atomic word from the growing SPSC invariant for publish or LINK.
proof fn growing_extract_word<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked writer: &SpscWriter,
    tracked wmeta: &GrowingWriterToken<R, E, V>,
    tracked instance: SpscTicketInstance,
    for_link: bool,
) -> (tracked out: (AtomicPointsTo<V>, GrowingCommitCtx<R, E, V>))
    requires
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Growing(gkey), spsc,
        ),
        writer.id() == gkey.writer,
        wmeta.id() == gkey.writer_meta,
        instance == wmeta@.instance,
        writer@.reserved,
        if for_link {
            wmeta@.growing && wmeta@.life_key.first < writer@.end
        } else {
            !wmeta@.growing && wmeta@.in_flight == Some(writer@.end)
        },
    ensures
        growing_ctx_ready(gkey, out.1, out.0, writer@, wmeta@, for_link),
        out.0.loc() == wmeta@.life_key.cells[(writer@.end % (gkey.slots as int)) as int],
{
    reveal(growing_ctx_ready);
    let tracked mut parts = spsc_into_growing(spsc, crate::queues::verus::growing_spsc::SpscKey::Growing(gkey));
    let ghost orig_parts = parts;
    parts.writer.agree(writer);
    parts.writer_meta.agree(wmeta);
    let ghost wgen = wmeta@.generation;
    assert(growing_life_valid(gkey, parts, wgen));
    let tracked (wl_parts, wl_inst) = parts.lives.tracked_remove(wgen);
    let ghost before_wl_parts = wl_parts;
    let tracked mut wl = Life::unpack(wl_parts, instance);
    let ghost before_wl = wl;
    let ghost rebuilt = crate::queues::verus::growing_spsc::GrowingSpscParts {
        lives: parts.lives.insert(wgen, (before_wl_parts, Ghost(before_wl.instance))),
        ..parts
    };
    assert(before_wl.instance == wl_inst@);
    assert(rebuilt.lives =~= orig_parts.lives);
    assert(rebuilt == orig_parts);
    let ghost idx = (writer@.end % (gkey.slots as int)) as usize;
    wl.key.index_is_mod(writer@.end);
    wl.slot_words(idx);
    let tracked point = wl.extract_word(idx);
    (point, (parts, wl, Ghost(before_wl_parts), Ghost(before_wl)))
}

/// Claims and extracts the active growing slot's atomic word in one atomic step for compact pointer slots.
proof fn growing_claim_and_extract<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked instance: SpscTicketInstance,
    tracked writer: &mut SpscWriter,
    tracked wmeta: &mut GrowingWriterToken<R, E, V>,
    before: ThreadView,
) -> (tracked out: (AtomicPointsTo<V>, GrowingCommitCtx<R, E, V>, crate::queues::verus::growing_physical::life::SlotRight))
    requires
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Growing(gkey), spsc,
        ),
        old(writer).id() == gkey.writer,
        old(wmeta).id() == gkey.writer_meta,
        instance == old(wmeta)@.instance,
        !old(writer)@.reserved,
        !old(wmeta)@.growing,
        old(wmeta)@.in_flight.is_none(),
        before.contains(old(writer)@.seen),
        2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
    ensures
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { in_flight: Some(old(writer)@.end), ..old(wmeta)@ }),
        growing_ctx_ready(gkey, out.1, out.0, final(writer)@, final(wmeta)@, false),
        out.0.loc() == old(wmeta)@.life_key.cells[(old(writer)@.end % (gkey.slots as int)) as int],
        out.2.position == old(writer)@.end,
        out.2.ticket.instance_id() == old(wmeta)@.life_key.registry,
        before.contains(out.2.mark@.seen),
        out.2.mark@.granted == before,
{
    let tracked parts = spsc_into_growing(spsc, crate::queues::verus::growing_spsc::SpscKey::Growing(gkey));
    let tracked inst2 = instance.clone();
    let tracked (claimed_parts, slot_right, _vac) =
        growing_claim_slot(gkey, parts, instance, writer, wmeta, before);
    let tracked (point, ctx) = growing_extract_word(
        gkey, spsc_growing(gkey, claimed_parts), writer, wmeta, inst2, false,
    );
    (point, ctx, slot_right)
}

/// Commits a growing item Release store back into the unified SPSC invariant.
proof fn growing_publish_commit<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<V>,
    tracked ctx: GrowingCommitCtx<R, E, V>,
    tracked slot_right: crate::queues::verus::growing_physical::life::SlotRight,
    tracked record: R,
    tracked point: AtomicPointsTo<V>,
    prior: AtomicPointsTo<V>,
    word: V,
    release: StoreData,
    before: ThreadView,
    after: ThreadView,
    init_view: ThreadView,
    tracked writer: &mut SpscWriter,
    tracked wmeta: &mut GrowingWriterToken<R, E, V>,
    tracked registry: &SpscRegistry,
) -> (tracked out: (SpscParts<R, E, V>, crate::queues::verus::publication_registry::EnqueuedPublication<R, V>))
    requires
        gkey.registry == Some(registry.id()),
        old(writer).id() == gkey.writer,
        old(wmeta).id() == gkey.writer_meta,
        growing_ctx_ready(gkey, ctx, prior, old(writer)@, old(wmeta)@, false),
        slot_right.position == old(writer)@.end,
        slot_right.ticket.instance_id() == old(wmeta)@.life_key.registry,
        (gkey.payload)(word),
        release.order == Ordering::Release,
        before.contains(init_view),
        init_view.contains(old(writer)@.seen),
        before.contains(slot_right.mark@.seen),
        before.contains(slot_right.mark@.granted),
        store_release(prior, point, before, after, word, release.timestamp, release.message_view),
        (old(wmeta)@.life_key.records)((old(writer)@.end % (gkey.slots as int)) as usize, Some(record), point,
            FrontMessage { stamp: release.timestamp, word, message: release.message_view }),
    ensures
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Growing(gkey), out.0,
        ),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress {
            end: old(writer)@.end + 1, reserved: false, seen: after, ..old(writer)@
        }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta { in_flight: None, ..old(wmeta)@ }),
        out.1.registry() == registry.id(),
        out.1.record() == (Publication {
            ticket: old(writer)@.end,
            cell: old(wmeta)@.life_key.cells[(old(writer)@.end % (gkey.slots as int)) as int],
            message: FrontMessage { stamp: release.timestamp, word, message: release.message_view },
            payload: record,
        }),
{
    reveal(growing_ctx_ready);
    let tracked (parts, wl, Ghost(before_wl_parts), Ghost(before_wl)) = ctx;
    ThreadView::contains_trans(before, init_view, writer@.seen);
    let tracked (next_parts, receipt) = growing_publish_slot(
        gkey, parts, wl, before_wl_parts, before_wl, slot_right,
        record, point, word, release, before, after, writer, wmeta, registry,
    );
    (spsc_growing(gkey, next_parts), receipt)
}

/// Commits a growing LINK Release store and installs the successor chunk's `Life`.
proof fn growing_link_commit<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<V>,
    tracked ctx: GrowingCommitCtx<R, E, V>,
    tracked right: SpscLinkRight,
    tracked point: AtomicPointsTo<V>,
    prior: AtomicPointsTo<V>,
    word: V,
    release: StoreData,
    before: ThreadView,
    after: ThreadView,
    tracked next_life: Life<Option<R>, E, V>,
    tracked next_bound: SpscEntryBound,
    tracked writer: &mut SpscWriter,
    tracked wmeta: &mut GrowingWriterToken<R, E, V>,
) -> (tracked out: SpscParts<R, E, V>)
    requires
        old(writer).id() == gkey.writer,
        old(wmeta).id() == gkey.writer_meta,
        growing_ctx_ready(gkey, ctx, prior, old(writer)@, old(wmeta)@, true),
        right.position == old(writer)@.end,
        right.ticket.instance_id() == old(wmeta)@.life_key.registry,
        word == gkey.link,
        release.order == Ordering::Release,
        before.contains(old(writer)@.seen),
        before.contains(right.mark@.seen),
        before.contains(right.mark@.granted),
        store_release(prior, point, before, after, word, release.timestamp, release.message_view),
        (old(wmeta)@.life_key.link_records)((old(writer)@.end % (gkey.slots as int)) as usize, None, point,
            FrontMessage { stamp: release.timestamp, word, message: release.message_view }),
        next_life.valid(),
        next_life.key.slots() == gkey.slots as int,
        next_life.key.empty == gkey.vacancy,
        next_life.key.full == gkey.payload,
        next_life.key.link == gkey.link,
        next_life.key.first == old(writer)@.end,
        next_life.consumed == old(writer)@.end,
        next_life.end == old(writer)@.end,
        next_life.frozen.is_none(),
        next_life.records == Map::<int, Option<R>>::empty(),
        forall |i: usize| i < gkey.slots && #[trigger] next_life.vacated.contains_key(i) ==>
            next_life.vacated[i].ticket < next_life.key.first,
        after.contains(next_life.key.initial),
        next_bound@.is_none(),
    ensures
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Growing(gkey), out,
        ),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { seen: after, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta {
            generation: old(wmeta)@.generation + 1,
            life_key: next_life.key,
            instance: next_life.instance,
            entry_bound: next_bound.id(),
            entered: false,
            growing: true,
            in_flight: None,
        }),
{
    reveal(growing_ctx_ready);
    let tracked (parts, wl, Ghost(before_wl_parts), Ghost(before_wl)) = ctx;
    let tracked next_parts = growing_link_and_advance(
        gkey, parts, wl, before_wl_parts, before_wl,
        right, point, word, release, before, after,
        next_life, next_bound, writer, wmeta,
    );
    spsc_growing(gkey, next_parts)
}

/// Sealed unified SPSC specs and proof helpers shared by [`TaggedSlot`] and [`PointerSlot`].
#[allow(private_bounds, private_interfaces, reason = "internal to the sealed queue protocol")]
pub(in crate::queues) trait SpscSlotSpec<T>: sealed::Sealed + returned::Payload<T> {
    spec fn spsc_claim_history() -> spec_fn(AtomicPointsTo<Self::MarkerWord>) -> ClaimedHistory;

    spec fn spsc_link_word() -> Self::MarkerWord;

    spec fn spsc_payload_word() -> spec_fn(Self::MarkerWord) -> bool;

    spec fn spsc_vacant(slots: Seq<Self>) -> spec_fn(usize, Self::Vacancy, ThreadView) -> bool;

    spec fn spsc_records(
        slots: Seq<Self>,
    ) -> spec_fn(usize, Option<Self::Record>, AtomicPointsTo<Self::MarkerWord>, FrontMessage<Self::MarkerWord>) -> bool;

    spec fn spsc_link_records(
        slots: Seq<Self>,
    ) -> spec_fn(usize, Option<Self::Record>, AtomicPointsTo<Self::MarkerWord>, FrontMessage<Self::MarkerWord>) -> bool;

    spec fn spsc_bounded_key_typed(
        key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>,
        slots: Seq<Self>,
    ) -> bool;

    proof fn spsc_word_axioms(slots: Seq<Self>)
        ensures
            Self::link_vacancy() != Self::spsc_link_word(),
            !(Self::spsc_payload_word())(Self::link_vacancy()),
            !(Self::spsc_payload_word())(Self::spsc_link_word()),
            Self::is_link(Self::spsc_link_word()),
            forall |i: usize, e: Self::Vacancy, a: ThreadView, b: ThreadView|
                #![trigger (Self::spsc_vacant(slots))(i, e, a), b.contains(a)]
                (Self::spsc_vacant(slots))(i, e, a) && b.contains(a) ==> (Self::spsc_vacant(slots))(i, e, b);

    #[allow(clippy::type_complexity, reason = "proof-only vacancy decomposition")]
    proof fn spsc_life_parts(
        slots: Seq<Self>, tracked vacancy: Self::Initialization, tracked seen: ViewSeen,
    ) -> (tracked out: (
        Map<usize, Self::Vacancy>,
        Map<usize, AtomicPointsTo<Self::MarkerWord>>,
        Ghost<Map<usize, nat>>,
        ViewSeen,
    ))
        requires Self::slots_vacant(slots, vacancy), slots.len() <= usize::MAX,
        ensures
            out.3@.contains(Self::vacancy_view(vacancy)),
            out.3@.contains(seen@),
            forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < slots.len(),
            forall |i: usize| #[trigger] out.0.contains_key(i) ==> (Self::spsc_vacant(slots))(i, out.0[i], out.3@),
            forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < slots.len(),
            forall |i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots.len(),
            forall |i: usize| i < slots.len() ==> {
                &&& (#[trigger] out.1[i]).loc() == slots[i as int].link_location()
                &&& front_history(out.1[i], out.2@[i], Self::link_vacancy(), None)
                &&& seen_at(out.1[i], out.3@, out.2@[i])
            };

    proof fn borrow_bounded_spsc<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked out: (&'a SpscShared<Self>, &'a SpscRegistry))
        requires Self::bounded_slots_match(*protocol, slots, key, namespace, reader, writer, initial),
        ensures
            out.0.is_bounded(),
            out.0.namespace() == namespace,
            out.0.constant().window == key,
            out.0.constant().reader == reader,
            out.0.constant().writer == writer,
            out.0.constant().initial == initial,
            out.0.constant().vacancy == Self::link_vacancy(),
            out.0.constant().payload == Self::spsc_payload_word(),
            out.0.constant().claim_history == Self::spsc_claim_history(),
            out.0.constant().registry == Some(out.1.id()),
            out.1.id() == Self::protocol_registry(*protocol),
            Self::spsc_bounded_key_typed(out.0.constant(), slots);
}

/// Sealed unified SPSC operations shared by [`TaggedSlot`] and [`PointerSlot`].
#[allow(private_bounds, private_interfaces, reason = "internal to the sealed queue protocol")]
pub(in crate::queues) trait SpscSlotOps<T>: SpscSlotSpec<T> {
    /// # Safety
    ///
    /// The caller must be the sole producer and own the writable slot at `writer@.end`.
    #[allow(clippy::too_many_arguments, clippy::type_complexity, reason = "ghost witnesses erase from native Rust")]
    unsafe fn publish_spsc(
        &self,
        value: T,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(registry): Tracked<&SpscRegistry>,
        Tracked(writer): Tracked<&mut SpscWriter>,
        Tracked(wmeta): Tracked<&mut Option<SpscWriterToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(role): Tracked<SpscRoleRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
        Ghost(producer_flag): Ghost<SpscRoleFlag>,
    ) -> (out: Tracked<(SpscRoleRight, SpscEnqueued<Self>)>)
        requires
            spsc_publish_ready(self, shared, registry, *old(writer), *old(wmeta), instance, role, old(view)@, slots, producer_flag),
        ensures
            spsc_publish_done(self, value, registry, *old(writer), *final(writer), *old(wmeta), *final(wmeta),
                role, out@.0, out@.1, old(view)@, final(view)@),
        opens_invariants any
        no_unwind;

    /// # Safety
    ///
    /// The caller must be the sole producer, have staged the successor chunk, and hold the frozen `LINK` slot.
    #[allow(clippy::too_many_arguments, clippy::type_complexity, reason = "ghost witnesses erase from native Rust")]
    unsafe fn link_spsc<C>(
        &self,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(writer): Tracked<&mut SpscWriter>,
        Tracked(wmeta): Tracked<&mut SpscWriterToken<Self>>,
        Tracked(instance): Tracked<SpscTicketInstance>,
        Tracked(right): Tracked<SpscLinkRight>,
        Tracked(staged): Tracked<StagedLink<C>>,
        Tracked(successor): Tracked<&AtomicPointsTo<*mut C>>,
        Tracked(next_life): Tracked<SpscLife<Self>>,
        Tracked(next_bound): Tracked<SpscEntryBound>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    ) -> (published: (
        Tracked<LinkPublication<C, Self::MarkerWord>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ))
        requires
            spsc_link_ready(self, shared, *old(writer), *old(wmeta), instance, right, staged,
                *successor, next_life, next_bound, old(view)@, slots),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress { seen: final(view)@, ..old(writer)@ }),
            final(wmeta).id() == old(wmeta).id(),
            final(wmeta)@ == (GrowingWriterMeta {
                generation: old(wmeta)@.generation + 1,
                life_key: next_life.key,
                instance: next_life.instance,
                entry_bound: next_bound.id(),
                entered: false,
                growing: true,
                in_flight: None,
            }),
            final(view)@.contains(old(view)@),
            published.0@.successor() == staged.write(),
            published.0@.marker() == Self::spsc_link_word(),
            published.0@.receipt().order == Ordering::Release,
            published.0@.receipt().message_view.contains(staged.write().cell.stored_at()),
            final(view)@.contains(published.0@.receipt().message_view),
            ReleasedSuccessor::issued(staged, published.0@.receipt(), published.1@),
        opens_invariants [shared.namespace()]
        no_unwind;
}

impl<T> SpscSlotSpec<T> for TaggedSlot<T> {
    closed spec fn spsc_claim_history() -> spec_fn(AtomicPointsTo<u8>) -> ClaimedHistory {
        |point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point))
    }

    closed spec fn spsc_link_word() -> u8 { LINK }

    closed spec fn spsc_payload_word() -> spec_fn(u8) -> bool { tagged_payload_word() }

    closed spec fn spsc_vacant(slots: Seq<Self>) -> spec_fn(usize, TaggedVacancy<T>, ThreadView) -> bool {
        |i: usize, v: TaggedVacancy<T>, seen: ThreadView| tagged_vacancy(slots, i, v, seen)
    }

    closed spec fn spsc_records(
        slots: Seq<Self>,
    ) -> spec_fn(usize, Option<TaggedRecord<T>>, AtomicPointsTo<u8>, FrontMessage<u8>) -> bool {
        |i: usize, rec: Option<TaggedRecord<T>>, point: AtomicPointsTo<u8>, msg: FrontMessage<u8>|
            rec matches Some(r) && tagged_records(slots, i, r, point, msg)
    }

    closed spec fn spsc_link_records(
        slots: Seq<Self>,
    ) -> spec_fn(usize, Option<TaggedRecord<T>>, AtomicPointsTo<u8>, FrontMessage<u8>) -> bool {
        |i: usize, rec: Option<TaggedRecord<T>>, point: AtomicPointsTo<u8>, msg: FrontMessage<u8>|
            rec.is_none() && i < slots.len() && point.loc() == slots[i as int].state.loc() && msg.word == LINK
    }

    closed spec fn spsc_bounded_key_typed(
        key: PhysicalKey<TaggedRecord<T>, TaggedVacancy<T>, u8>,
        slots: Seq<Self>,
    ) -> bool {
        &&& key.vacancy == EMPTY
        &&& key.payload == tagged_payload_word()
        &&& key.window.cells == physical_cells(slots, |slot: TaggedSlot<T>| slot.bounded_word())
        &&& key.records == (|i: usize, r: TaggedRecord<T>, p: AtomicPointsTo<u8>, m: FrontMessage<u8>|
            tagged_records(slots, i, r, p, m))
        &&& key.vacant == (|i: usize, v: TaggedVacancy<T>, s: ThreadView| tagged_vacancy(slots, i, v, s))
    }

    proof fn spsc_word_axioms(slots: Seq<Self>) {
        expose_tagged_link_constants::<T>(LINK);
        assert(Self::link_vacancy() == EMPTY);
        assert(Self::spsc_link_word() == LINK);
        assert(Self::is_link(LINK));
        assert forall |i: usize, e: TaggedVacancy<T>, a: ThreadView, b: ThreadView|
            #![trigger (Self::spsc_vacant(slots))(i, e, a), b.contains(a)]
            (Self::spsc_vacant(slots))(i, e, a) && b.contains(a)
            implies (Self::spsc_vacant(slots))(i, e, b) by {
            tagged_vacancy_later(slots, i, e, a, b);
        };
    }

    proof fn spsc_life_parts(
        slots: Seq<Self>, tracked vacancy: Self::Initialization, tracked seen: ViewSeen,
    ) -> (tracked out: (
        Map<usize, TaggedVacancy<T>>,
        Map<usize, AtomicPointsTo<u8>>,
        Ghost<Map<usize, nat>>,
        ViewSeen,
    )) {
        expose_tagged_vacancy_spec(slots, vacancy);
        expose_tagged_link_constants::<T>(EMPTY);
        let tracked out = tagged_vacant_to_life_parts(slots, vacancy, seen);
        assert forall |i: usize| i < slots.len() implies (#[trigger] out.1[i]).loc() == slots[i as int].link_location() by {
            expose_tagged_link_words(&slots[i as int], EMPTY);
        };
        out
    }

    proof fn borrow_bounded_spsc<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked out: (&'a SpscShared<Self>, &'a SpscRegistry)) {
        expose_tagged_link_constants::<T>(EMPTY);
        expose_tagged_protocol_registry(*protocol);
        super::empty_slots::tagged_bounded_slots_match(
            *protocol, slots, key, namespace, reader, writer, initial,
        );
        let tracked shared = protocol.borrow_slots_physical();
        let tracked registry = protocol.publication_instance();
        (shared, registry)
    }
}

impl<T: CompactPointer> SpscSlotSpec<T> for PointerSlot<T> {
    closed spec fn spsc_claim_history() -> spec_fn(AtomicPointsTo<*mut u8>) -> ClaimedHistory {
        |point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))
    }

    closed spec fn spsc_link_word() -> *mut u8 { ptr::null_mut::<u8>().with_addr(LINK_ADDRESS) }

    closed spec fn spsc_payload_word() -> spec_fn(*mut u8) -> bool { compact_payload_word() }

    closed spec fn spsc_vacant(_slots: Seq<Self>) -> spec_fn(usize, (), ThreadView) -> bool {
        |_i: usize, _v: (), _seen: ThreadView| true
    }

    closed spec fn spsc_records(
        slots: Seq<Self>,
    ) -> spec_fn(usize, Option<CompactRecord<T>>, AtomicPointsTo<*mut u8>, FrontMessage<*mut u8>) -> bool {
        |i: usize, rec: Option<CompactRecord<T>>, point: AtomicPointsTo<*mut u8>, msg: FrontMessage<*mut u8>|
            rec matches Some(r) && compact_records(slots, i, r, point, msg)
    }

    closed spec fn spsc_link_records(
        slots: Seq<Self>,
    ) -> spec_fn(usize, Option<CompactRecord<T>>, AtomicPointsTo<*mut u8>, FrontMessage<*mut u8>) -> bool {
        |i: usize, rec: Option<CompactRecord<T>>, point: AtomicPointsTo<*mut u8>, msg: FrontMessage<*mut u8>|
            rec.is_none() && i < slots.len() && point.loc() == slots[i as int].ptr.loc()
                && msg.word == ptr::null_mut::<u8>().with_addr(LINK_ADDRESS)
    }

    closed spec fn spsc_bounded_key_typed(
        key: PhysicalKey<CompactRecord<T>, (), *mut u8>,
        slots: Seq<Self>,
    ) -> bool {
        &&& key.vacancy == ptr::null_mut::<u8>()
        &&& key.payload == compact_payload_word()
        &&& key.window.cells == physical_cells(slots, |slot: PointerSlot<T>| slot.bounded_word())
        &&& key.records == (|i: usize, r: CompactRecord<T>, p: AtomicPointsTo<*mut u8>, m: FrontMessage<*mut u8>|
            compact_records(slots, i, r, p, m))
        &&& key.vacant == (|_i: usize, _v: (), _s: ThreadView| true)
    }

    proof fn spsc_word_axioms(slots: Seq<Self>) {
        let ghost link = Self::spsc_link_word();
        expose_compact_link_constants::<T>(link);
        let ghost empty = Self::link_vacancy();
        assert(empty == ptr::null_mut::<u8>());
        assert(empty.addr() == 0);
        assert(link.addr() == LINK_ADDRESS);
        assert(empty != link);
        assert(Self::is_link(link));
    }

    proof fn spsc_life_parts(
        slots: Seq<Self>, tracked vacancy: Self::Initialization, tracked seen: ViewSeen,
    ) -> (tracked out: (
        Map<usize, ()>,
        Map<usize, AtomicPointsTo<*mut u8>>,
        Ghost<Map<usize, nat>>,
        ViewSeen,
    )) {
        expose_compact_vacancy_spec(slots, vacancy);
        expose_compact_link_constants::<T>(ptr::null_mut());
        let tracked out = compact_vacant_to_life_parts(slots, vacancy, seen);
        assert forall |i: usize| i < slots.len() implies (#[trigger] out.1[i]).loc() == slots[i as int].link_location() by {
            expose_compact_link_words(&slots[i as int], ptr::null_mut());
        };
        out
    }

    proof fn borrow_bounded_spsc<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked out: (&'a SpscShared<Self>, &'a SpscRegistry)) {
        expose_compact_link_constants::<T>(ptr::null_mut());
        expose_compact_protocol_registry(*protocol);
        super::empty_slots::compact_bounded_slots_match(
            *protocol, slots, key, namespace, reader, writer, initial,
        );
        let tracked shared = protocol.borrow_slots_physical();
        let tracked registry = protocol.publication_instance();
        (shared, registry)
    }
}

} // verus!

#[verus_verify]
impl<T> SpscSlotOps<T> for TaggedSlot<T> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn publish_spsc(
        &self,
        value: T,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _writer: Tracked<&mut SpscWriter>,
        _wmeta: Tracked<&mut Option<SpscWriterToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _role: Tracked<SpscRoleRight>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
        _producer_flag: Ghost<SpscRoleFlag>,
    ) -> Tracked<(SpscRoleRight, SpscEnqueued<Self>)> {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked writer = _writer.get();
            let tracked wmeta = _wmeta.get();
            let tracked view = _view.get();
            let tracked role = _role.get();
            let ghost role_ghost = role;
            let tracked instance = _instance.get();
            let ghost slots = _slots@;
            let ghost producer_flag = _producer_flag@;
            let ghost init_view = view@;
            let ghost idx = (writer@.end % (slots.len() as int)) as usize;
            let tracked mut cell;
            let tracked mut rear_opt = None;
            let tracked mut slot_right_opt = None;
            let tracked mut role_opt = None;
            let tracked mut inst2_opt = None;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                proof {
                    if shared.is_bounded() {
                        let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
                        let tracked (reserved, rear, vac, Ghost(req)) =
                            lend_rear_vacancy_spsc(producer_flag, shared.constant(), live, writer, view@, role);
                        spsc = spsc_bounded(shared.constant(), reserved);
                        cell = take_tagged_vacancy(slots, idx, vac, req, *view);
                        rear_opt = Some(rear);
                    } else {
                        let tracked parts = spsc_into_growing(spsc, shared.spsc_key());
                        let tracked wm = wmeta.tracked_borrow_mut();
                        let tracked inst1 = instance.tracked_unwrap();
                        let tracked inst2 = inst1.clone();
                        let tracked (next_parts, right, vac) =
                            growing_claim_slot(shared.growing_key(), parts, inst1, writer, wm, view@);
                        spsc = spsc_growing(shared.growing_key(), next_parts);
                        cell = take_tagged_vacancy(slots, idx, vac, right.mark@.seen, *view);
                        slot_right_opt = Some(right);
                        role_opt = Some(role);
                        inst2_opt = Some(inst2);
                    }
                }
            });
        }};
        {
            proof_with! { Tracked(&mut cell) }
            self.value.put(value);
        }
        proof_decl! {
            let tracked (staged, initialized) = ViewAt::new_incl(cell, *view);
            *view = initialized;
            let ghost before = view@;
            let tracked mut returned_role;
            let tracked mut enqueued;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked mut point;
                let tracked mut bounded_ctx = None;
                let tracked mut growing_ctx = None;
                let ghost prior;
                proof {
                    if shared.is_bounded() {
                        self.bounded_word_is_tag();
                        expose_tagged_link_words(self, FULL);
                        let tracked (pt, ctx) = bounded_extract_after_reserve(
                            shared.constant(), spsc, writer, rear_opt.tracked_unwrap(), before, init_view,
                        );
                        point = pt;
                        bounded_ctx = Some(ctx);
                    } else {
                        expose_tagged_link_words(self, FULL);
                        let tracked wm = wmeta.tracked_borrow();
                        let tracked (pt, ctx) = growing_extract_word(
                            shared.growing_key(), spsc, writer, wm, inst2_opt.tracked_unwrap(), false,
                        );
                        point = pt;
                        growing_ctx = Some(ctx);
                    }
                    prior = point;
                }
                let Tracked(seal) = self.state.publish_tag(Tracked(&mut point), Tracked(&mut *view));
                proof {
                    let ghost release = seal.receipt();
                    let tracked published = PublishedValue::from_tag_release(self, point, staged, seal);
                    let tracked right_rec = published.pack_recorded(slots, idx, point);
                    returned::expose_tagged_item(right_rec);
                    if shared.is_bounded() {
                        let tracked (next_spsc, role_out, receipt) = bounded_publish_commit(
                            shared.constant(), bounded_ctx.tracked_unwrap(), point, prior,
                            right_rec, FULL, release, before, view@, init_view, role_ghost, writer, registry,
                        );
                        spsc = next_spsc;
                        returned_role = role_out;
                        enqueued = receipt;
                    } else {
                        let tracked wm = wmeta.tracked_borrow_mut();
                        let tracked slot_right = slot_right_opt.tracked_unwrap();
                        ThreadView::contains_trans(before, init_view, slot_right.mark@.seen);
                        let tracked (next_spsc, receipt) = growing_publish_commit(
                            shared.growing_key(), growing_ctx.tracked_unwrap(), slot_right,
                            right_rec, point, prior, FULL, release, before, view@, init_view,
                            writer, wm, registry,
                        );
                        spsc = next_spsc;
                        returned_role = role_opt.tracked_unwrap();
                        enqueued = receipt;
                    }
                    ThreadView::contains_trans(view@, before, init_view);
                }
            });
            Tracked((returned_role, enqueued))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn link_spsc<C>(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _writer: Tracked<&mut SpscWriter>,
        _wmeta: Tracked<&mut SpscWriterToken<Self>>,
        _instance: Tracked<SpscTicketInstance>,
        _right: Tracked<SpscLinkRight>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Tracked<&AtomicPointsTo<*mut C>>,
        _next_life: Tracked<SpscLife<Self>>,
        _next_bound: Tracked<SpscEntryBound>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (
        Tracked<LinkPublication<C, u8>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked writer = _writer.get();
            let tracked wmeta = _wmeta.get();
            let tracked instance = _instance.get();
            let tracked right = _right.get();
            let tracked staged = _staged.get();
            let tracked next_life = _next_life.get();
            let tracked next_bound = _next_bound.get();
            let tracked successor = _successor.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost before = view@;
            let ghost idx = (writer@.end % (slots.len() as int)) as usize;
            let tracked mut out_pub;
            let tracked mut out_rel;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked ctx;
                let tracked mut point;
                let ghost prior;
                proof {
                    expose_tagged_link_words(self, LINK);
                    let tracked (pt, extracted_ctx) =
                        growing_extract_word(shared.growing_key(), spsc, writer, wmeta, instance, true);
                    point = pt;
                    ctx = extracted_ctx;
                    prior = point;
                }
                let Ghost(release) = self.state.atomic.store(
                    LINK, Ordering::Release, Tracked(&mut *view), Tracked(&mut point),
                );
                proof {
                    let tracked (publication, released) =
                        published_link(staged, prior, point, LINK, before, view@, release);
                    ThreadView::contains_trans(view@, before, next_life.key.initial);
                    spsc = growing_link_commit(
                        shared.growing_key(), ctx, right, point, prior, LINK, release,
                        before, view@, next_life, next_bound, writer, wmeta,
                    );
                    out_pub = publication;
                    out_rel = released;
                }
            });
            (Tracked(out_pub), Tracked(out_rel))
        }}
    }
}

#[verus_verify]
impl<T: CompactPointer> SpscSlotOps<T> for PointerSlot<T> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn publish_spsc(
        &self,
        value: T,
        _shared: Tracked<&SpscShared<Self>>,
        _registry: Tracked<&SpscRegistry>,
        _writer: Tracked<&mut SpscWriter>,
        _wmeta: Tracked<&mut Option<SpscWriterToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _role: Tracked<SpscRoleRight>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
        _producer_flag: Ghost<SpscRoleFlag>,
    ) -> Tracked<(SpscRoleRight, SpscEnqueued<Self>)> {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked registry = _registry.get();
            let tracked writer = _writer.get();
            let tracked wmeta = _wmeta.get();
            let tracked view = _view.get();
            let tracked role = _role.get();
            let ghost role_ghost = role;
            let tracked instance = _instance.get();
            let ghost slots = _slots@;
            let ghost producer_flag = _producer_flag@;
            let ghost init_view = view@;
            let ghost idx = (writer@.end % (slots.len() as int)) as usize;
            let tracked owner;
        }
        let raw = {
            proof_with! { Tracked(&mut *view) => Tracked(owner) }
            Self::stage_payload(value)
        };
        proof_decl! {
            let ghost before = view@;
            let tracked mut returned_role;
            let tracked mut enqueued;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked mut point;
                let tracked mut bounded_ctx = None;
                let tracked mut growing_ctx = None;
                let ghost prior;
                proof {
                    if shared.is_bounded() {
                        self.bounded_word_is_tag();
                        expose_compact_link_words(self, raw);
                        let tracked (pt, ctx) = bounded_reserve_and_extract(
                            producer_flag, shared.constant(), spsc, writer, role, before, init_view,
                        );
                        point = pt;
                        bounded_ctx = Some(ctx);
                    } else {
                        expose_compact_link_words(self, raw);
                        let tracked wm = wmeta.tracked_borrow_mut();
                        ThreadView::contains_trans(before, init_view, writer@.seen);
                        let tracked (pt, ctx, slot_right) = growing_claim_and_extract(
                            shared.growing_key(), spsc, instance.tracked_unwrap(), writer, wm, before,
                        );
                        point = pt;
                        growing_ctx = Some((ctx, slot_right, role));
                    }
                    prior = point;
                }
                let Tracked(seal) = self.ptr.atomic.store_for_peek(raw, Tracked(&mut point), Tracked(&mut *view));
                proof {
                    let ghost release = seal.receipt();
                    let tracked right_rec = pack_release(slots, idx, point, owner, seal, raw, value);
                    returned::expose_compact_item(right_rec);
                    if shared.is_bounded() {
                        let tracked (next_spsc, role_out, receipt) = bounded_publish_commit(
                            shared.constant(), bounded_ctx.tracked_unwrap(), point, prior,
                            right_rec, raw, release, before, view@, init_view, role_ghost, writer, registry,
                        );
                        spsc = next_spsc;
                        returned_role = role_out;
                        enqueued = receipt;
                    } else {
                        let tracked (ctx, slot_right, role_out) = growing_ctx.tracked_unwrap();
                        let tracked wm = wmeta.tracked_borrow_mut();
                        let tracked (next_spsc, receipt) = growing_publish_commit(
                            shared.growing_key(), ctx, slot_right,
                            right_rec, point, prior, raw, release, before, view@, init_view,
                            writer, wm, registry,
                        );
                        spsc = next_spsc;
                        returned_role = role_out;
                        enqueued = receipt;
                    }
                    ThreadView::contains_trans(view@, before, init_view);
                }
            });
            Tracked((returned_role, enqueued))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn link_spsc<C>(
        &self,
        _shared: Tracked<&SpscShared<Self>>,
        _writer: Tracked<&mut SpscWriter>,
        _wmeta: Tracked<&mut SpscWriterToken<Self>>,
        _instance: Tracked<SpscTicketInstance>,
        _right: Tracked<SpscLinkRight>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Tracked<&AtomicPointsTo<*mut C>>,
        _next_life: Tracked<SpscLife<Self>>,
        _next_bound: Tracked<SpscEntryBound>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (
        Tracked<LinkPublication<C, *mut u8>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked writer = _writer.get();
            let tracked wmeta = _wmeta.get();
            let tracked instance = _instance.get();
            let tracked right = _right.get();
            let tracked staged = _staged.get();
            let tracked next_life = _next_life.get();
            let tracked next_bound = _next_bound.get();
            let tracked successor = _successor.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost before = view@;
            let ghost idx = (writer@.end % (slots.len() as int)) as usize;
            let tracked mut out_pub;
            let tracked mut out_rel;
        }
        // Strict provenance: the marker is the null pointer moved to the LINK address.
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked ctx;
                let tracked mut point;
                let ghost prior;
                proof {
                    expose_compact_link_words(self, marker);
                    let tracked (pt, extracted_ctx) =
                        growing_extract_word(shared.growing_key(), spsc, writer, wmeta, instance, true);
                    point = pt;
                    ctx = extracted_ctx;
                    prior = point;
                }
                let Ghost(release) = self.ptr.atomic.store(
                    marker, Ordering::Release, Tracked(&mut *view), Tracked(&mut point),
                );
                proof {
                    let tracked (publication, released) =
                        published_link(staged, prior, point, marker, before, view@, release);
                    ThreadView::contains_trans(view@, before, next_life.key.initial);
                    spsc = growing_link_commit(
                        shared.growing_key(), ctx, right, point, prior, marker, release,
                        before, view@, next_life, next_bound, writer, wmeta,
                    );
                    out_pub = publication;
                    out_rel = released;
                }
            });
            (Tracked(out_pub), Tracked(out_rel))
        }}
    }
}
