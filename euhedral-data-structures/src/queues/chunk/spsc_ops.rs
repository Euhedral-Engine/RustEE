// verus: proven
//! Unified single-producer slot publication and growth-link operations across slot layouts.

#[cfg(verus_keep_ghost)]
mod types;

#[cfg(verus_keep_ghost)]
use super::boxed_storage::link_types::LinkPublication;
use super::boxed_storage::link_types::{LinkPublicationParts, ReleasedSuccessor, StagedLink};
use super::boxed_storage::spsc_ops_types::{
    SpscEnqueued, SpscEntryBound, SpscHandoffLoan, SpscHandoffTable, SpscLife, SpscLifeReader,
    SpscLinkRight, SpscRegistry, SpscRoleFlag, SpscRoleRight, SpscShared, SpscTicketInstance,
    SpscWriter, SpscWriterToken,
};
#[cfg(verus_keep_ghost)]
use super::compact_allocation::{compact_payload_word, compact_vacant_to_life_parts};
#[cfg(verus_keep_ghost)]
use super::compact_payload::CompactRead;
#[cfg(verus_keep_ghost)]
use super::compact_payload::pack_release;
#[cfg(verus_keep_ghost)]
use super::compact_payload::physical::{
    PublicationParts as CompactRecord, compact_parked_front_facts, compact_parked_front_valid,
    compact_parked_front_valid_later, packed_item, records as compact_records,
};
use super::empty_slots::sealed;
#[cfg(verus_keep_ghost)]
use super::empty_slots::sealed::Sealed;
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
use super::tagged_payload::physical::{
    PublicationParts as TaggedRecord, Vacancy as TaggedVacancy, records as tagged_records,
    tagged_parked_front_facts, tagged_parked_front_valid, tagged_parked_front_valid_later,
};
#[cfg(verus_keep_ghost)]
use super::tagged_payload::{PublishedValue, ReadableValue};
use super::{CompactPointer, LINK, LINK_ADDRESS, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{EMPTY, FULL};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::{ClaimedHistory, FrontClaim};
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
use crate::queues::verus::growing_physical::life::{Life, Reader, seen_at};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::{self, Loan, Released};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::handoff::{close_handoff_table, open_handoff_table};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    GrowingSpscKey, GrowingWriterMeta, GrowingWriterToken, HandoffMeta, HandoffTableInvariant,
    SpscParts, growing_claim_slot, growing_life_valid, growing_link_and_advance,
    growing_publish_slot, spsc_bounded, spsc_growing, spsc_into_bounded, spsc_into_growing,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::{Publication, registry_empties};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::spsc_front_park::{
    BoundedFrontPark, ParkedFrontEntry, spsc_front_park_namespace,
};
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, group_view_history, store_release};
use euhedral_weak_memory::thread_view::{Objective, ViewSeen};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use types::{BoundedCommitCtx, GrowingCommitCtx};
#[cfg(verus_keep_ghost)]
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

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
    &&& new_view.contains(enqueued.record().message.message)
}

pub(in crate::queues) open spec fn spsc_link_ready<T, S: SpscSlotSpec<T>, C: returned::Allocation<S>, X: Objective>(
    core: &C::Queue,
    old_ptr: *mut C,
    tail: i64,
    old_loan: Loan<Frac<C::OwnedLease>>,
    handoff: &HandoffTableInvariant<C::OwnedLease, LinkPublicationParts<C, S::MarkerWord>, X, S::Record, S::Vacancy, S::MarkerWord>,
    extra: X,
    shared: &SpscShared<S>,
    writer: SpscWriter,
    wmeta: SpscWriterToken<S>,
    instance: SpscTicketInstance,
    right: SpscLinkRight,
    staged: StagedLink<C>,
    successor: AtomicPointsTo<*mut C>,
    next_life: SpscLife<S>,
    next_life_reader: GhostVar<Reader<Option<S::Record>, S::Vacancy>>,
    next_bound: SpscEntryBound,
    next_ids: (Loc, Loc),
    view: ThreadView,
    slots: Seq<S>,
) -> bool {
    let gkey = shared.growing_key();
    let idx = (writer@.end % (slots.len() as int)) as usize;
    &&& !shared.is_bounded()
    &&& handoff.namespace() != shared.namespace()
    &&& handoff.constant().meta_loc == gkey.handoff_meta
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
    &&& view.contains(old_loan.thread_view())
    &&& C::binds_owned(old_loan.value().resource(), old_ptr)
    &&& C::owned_slots(old_loan.value().resource()) == slots
    &&& C::size(core) == slots.len()
    &&& C::index(core, tail) == idx as int
    &&& view.contains(C::owned_initialized(old_loan.value().resource()))
    &&& slots.len() == gkey.slots
    &&& 0 < slots.len() <= usize::MAX
    &&& 0 <= writer@.end % (slots.len() as int) < slots.len()
    &&& slots[idx as int].link_location() == staged.write().slot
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
    &&& next_life.loaned_word.is_none()
    &&& next_life.key.slots() == gkey.slots as int
    &&& next_life.key.empty == gkey.vacancy
    &&& next_life.key.full == gkey.payload
    &&& next_life.key.link == gkey.link
    &&& next_life.key.first == writer@.end
    &&& next_life.consumed == writer@.end
    &&& next_life.end == writer@.end
    &&& next_life.floor == next_life.key.initial
    &&& next_life.frozen.is_none()
    &&& next_life.records == Map::<int, Option<S::Record>>::empty()
    &&& next_life_reader.id() == next_life.key.reader
    &&& next_life_reader@ == next_life.reader@
    &&& (forall |i: usize| i < gkey.slots && #[trigger] next_life.vacated.contains_key(i) ==>
        next_life.vacated[i].ticket < next_life.key.first)
    &&& (forall |i: usize| i < gkey.slots ==>
        next_life.floor.contains((#[trigger] next_life.all_points()[i]).hist().thread_view(next_life.empties[i])))
    &&& next_bound@.is_none()
    &&& (forall |parts: LinkPublicationParts<C, S::MarkerWord>, r: Released<Frac<C::OwnedLease>>|
        #![trigger (handoff.constant().entry_valid)(
            wmeta@.generation,
            HandoffMeta {
                position: writer@.end,
                link_stamp: LinkPublication::from_parts(parts).receipt().timestamp,
                link_word: S::spsc_link_word(),
                link_view: LinkPublication::from_parts(parts).receipt().message_view,
                link_cell: slots[idx as int].link_location(),
                old_share_id: wmeta@.share_id,
                old_marker_claim: wmeta@.marker_claim,
                next_first: next_life.key.first,
                next_initial: next_life.key.initial,
                next_cells: next_life.key.cells,
                next_vacant: next_life.key.vacant,
                next_records: next_life.key.records,
                next_link_records: next_life.key.link_records,
                next_entry_bound: next_bound.id(),
                next_instance: next_life.instance,
                next_share_id: next_ids.0,
                next_marker_claim: next_ids.1,
            },
            extra, parts, r,
        )]
        LinkPublication::from_parts(parts).successor() == staged.write()
        && LinkPublication::from_parts(parts).marker() == S::spsc_link_word()
        && LinkPublication::from_parts(parts).receipt().order == Ordering::Release
        && LinkPublication::from_parts(parts).receipt().message_view.contains(view)
        && loan::valid(r)
        && loan::value(r) == old_loan.value()
        && r.0.thread_view() == old_loan.thread_view()
        ==> (handoff.constant().entry_valid)(
            wmeta@.generation,
            HandoffMeta {
                position: writer@.end,
                link_stamp: LinkPublication::from_parts(parts).receipt().timestamp,
                link_word: S::spsc_link_word(),
                link_view: LinkPublication::from_parts(parts).receipt().message_view,
                link_cell: slots[idx as int].link_location(),
                old_share_id: wmeta@.share_id,
                old_marker_claim: wmeta@.marker_claim,
                next_first: next_life.key.first,
                next_initial: next_life.key.initial,
                next_cells: next_life.key.cells,
                next_vacant: next_life.key.vacant,
                next_records: next_life.key.records,
                next_link_records: next_life.key.link_records,
                next_entry_bound: next_bound.id(),
                next_instance: next_life.instance,
                next_share_id: next_ids.0,
                next_marker_claim: next_ids.1,
            },
            extra, parts, r,
        ))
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
    assert forall |v: ThreadView| #[trigger] registry_empties(journal.0).contains((progress.end, v)) implies
        !v.contains(message.message) by {
        let old_cell = all_cells(reserved_cells, loan)[idx];
        assert(old_cell == (prior, empty));
        assert(prior.get_timestamp(v) matches Some(s) && s <= empty@.0);
        point.get_timestamp_loc(prior, v);
        assert(empty@.0 < release.timestamp);
        if v.contains(message.message) {
            point.get_timestamp_monotonic(v, message.message);
            assert(release.timestamp <= prior.get_timestamp(v).unwrap());
            assert(false);
        }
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
        implies writer@.seen.contains(next.1.1.0@[j].1.message)
            || next.1.1.1.0.0@.seen.contains(next.1.1.0@[j].1.message) by {
        if j != idx {
            assert(publication@.contains_key(j));
            if progress.seen.contains(publication@[j].1.message) {
                ThreadView::contains_trans(before, progress.seen, publication@[j].1.message);
                ThreadView::contains_trans(after, before, publication@[j].1.message);
            }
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
    gkey: GrowingSpscKey<R, V>,
    ctx: GrowingCommitCtx<R, E, V>,
    prior: AtomicPointsTo<V>,
    writer: WriterProgress,
    wmeta: GrowingWriterMeta<R, E, V>,
    for_link: bool,
) -> bool {
    let (parts, wl, wl_reader, Ghost(before_wl_parts), Ghost(before_wl)) = ctx;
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
            lives: parts.lives.insert(
                wmeta.generation,
                (before_wl_parts, (Ghost((before_wl.instance, wmeta.share_id, wmeta.marker_claim)), wl_reader)),
            ),
            ..parts
        },
    )
    &&& wl.without_word(before_wl, idx)
}

/// Extracts the active slot's atomic word from the growing SPSC invariant for publish or LINK.
proof fn growing_extract_word<R: Objective, E: Objective, V>(
    gkey: GrowingSpscKey<R, V>,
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
    let tracked (wl_parts, (wl_ids, wl_reader)) = parts.lives.tracked_remove(wgen);
    let ghost before_wl_parts = wl_parts;
    let tracked mut wl = Life::unpack(wl_parts, instance);
    let ghost before_wl = wl;
    let ghost rebuilt = crate::queues::verus::growing_spsc::GrowingSpscParts {
        lives: parts.lives.insert(
            wgen,
            (before_wl_parts, (Ghost((before_wl.instance, wmeta@.share_id, wmeta@.marker_claim)), wl_reader)),
        ),
        ..parts
    };
    assert(wl_ids@ == (before_wl.instance, wmeta@.share_id, wmeta@.marker_claim));
    assert(rebuilt.lives =~= orig_parts.lives);
    assert(rebuilt == orig_parts);
    let ghost idx = (writer@.end % (gkey.slots as int)) as usize;
    wl.key.index_is_mod(writer@.end);
    // Even if the consumer holds a loaned compact front on the same chunk, `writer.end` is Claimed/Freezing
    // while `wl.consumed` is Loaned, so their ring indices differ.
    if let Some((li, _)) = wl.loaned_word {
        assert(wl.hold() is Loaned);
        assert(writer@.end != wl.consumed);
        wl.live_slots_differ(writer@.end, wl.consumed);
        assert(idx != li);
    }
    wl.slot_words(idx);
    let tracked point = wl.extract_word(idx);
    (point, (parts, wl, wl_reader, Ghost(before_wl_parts), Ghost(before_wl)))
}

/// Claims and extracts the active growing slot's atomic word in one atomic step for compact pointer slots.
proof fn growing_claim_and_extract<R: Objective, E: Objective, V>(
    gkey: GrowingSpscKey<R, V>,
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
    gkey: GrowingSpscKey<R, V>,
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
    let tracked (parts, wl, wl_reader, Ghost(before_wl_parts), Ghost(before_wl)) = ctx;
    ThreadView::contains_trans(before, init_view, writer@.seen);
    let tracked (next_parts, receipt) = growing_publish_slot(
        gkey, parts, wl, before_wl_parts, before_wl, wl_reader, slot_right,
        record, point, word, release, before, after, writer, wmeta, registry,
    );
    (spsc_growing(gkey, next_parts), receipt)
}

/// Commits a growing LINK Release store, updates the shared handoff metadata atomically,
/// and installs the successor chunk's `Life`.
proof fn growing_link_commit<R: Objective, E: Objective, V>(
    gkey: GrowingSpscKey<R, V>,
    tracked ctx: GrowingCommitCtx<R, E, V>,
    tracked right: SpscLinkRight,
    tracked point: AtomicPointsTo<V>,
    prior: AtomicPointsTo<V>,
    word: V,
    release: StoreData,
    before: ThreadView,
    after: ThreadView,
    tracked next_life: Life<Option<R>, E, V>,
    tracked next_life_reader: GhostVar<Reader<Option<R>, E>>,
    tracked next_bound: SpscEntryBound,
    next_ids: (Loc, Loc),
    tracked meta_auth: &mut GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    tracked writer: &mut SpscWriter,
    tracked wmeta: &mut GrowingWriterToken<R, E, V>,
) -> (tracked out: (SpscParts<R, E, V>, Ghost<HandoffMeta<R, E, V>>))
    requires
        old(writer).id() == gkey.writer,
        old(wmeta).id() == gkey.writer_meta,
        old(meta_auth).id() == gkey.handoff_meta,
        growing_ctx_ready(gkey, ctx, prior, old(writer)@, old(wmeta)@, true),
        right.position == old(writer)@.end,
        right.ticket.instance_id() == old(wmeta)@.life_key.registry,
        word == gkey.link,
        release.order == Ordering::Release,
        before.contains(old(writer)@.seen),
        before.contains(right.mark@.seen),
        before.contains(right.mark@.granted),
        before.contains(next_life.key.initial),
        store_release(prior, point, before, after, word, release.timestamp, release.message_view),
        (old(wmeta)@.life_key.link_records)((old(writer)@.end % (gkey.slots as int)) as usize, None, point,
            FrontMessage { stamp: release.timestamp, word, message: release.message_view }),
        next_life.valid(),
        next_life.loaned_word.is_none(),
        next_life.key.slots() == gkey.slots as int,
        next_life.key.empty == gkey.vacancy,
        next_life.key.full == gkey.payload,
        next_life.key.link == gkey.link,
        next_life.key.first == old(writer)@.end,
        next_life.consumed == old(writer)@.end,
        next_life.end == old(writer)@.end,
        next_life.floor == next_life.key.initial,
        next_life.frozen.is_none(),
        next_life.records == Map::<int, Option<R>>::empty(),
        next_life_reader.id() == next_life.key.reader,
        next_life_reader@ == next_life.reader@,
        forall |i: usize| i < gkey.slots && #[trigger] next_life.vacated.contains_key(i) ==>
            next_life.vacated[i].ticket < next_life.key.first,
        forall |i: usize| i < gkey.slots ==>
            next_life.floor.contains((#[trigger] next_life.all_points()[i]).hist().thread_view(next_life.empties[i])),
        next_bound@.is_none(),
    ensures
        crate::queues::verus::growing_spsc::SpscInterval::inv(
            crate::queues::verus::growing_spsc::SpscKey::Growing(gkey), out.0,
        ),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { seen: after, ..old(writer)@ }),
        final(wmeta).id() == old(wmeta).id(),
        final(wmeta)@ == (GrowingWriterMeta {
            generation: old(wmeta)@.generation + 1,
            life_key: next_life.key,
            instance: next_life.instance,
            entry_bound: next_bound.id(),
            share_id: next_ids.0,
            marker_claim: next_ids.1,
            entered: false,
            growing: true,
            in_flight: None,
            prev_link_view: Some(release.message_view),
        }),
        !old(meta_auth)@.contains_key(old(wmeta)@.generation),
        final(meta_auth).id() == old(meta_auth).id(),
        final(meta_auth)@ == old(meta_auth)@.insert(old(wmeta)@.generation, out.1@),
        out.1@ == (HandoffMeta {
            position: old(writer)@.end,
            link_stamp: release.timestamp,
            link_word: word,
            link_view: release.message_view,
            link_cell: old(wmeta)@.life_key.cells[(old(writer)@.end % (gkey.slots as int)) as int],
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
            next_share_id: next_ids.0,
            next_marker_claim: next_ids.1,
        }),
{
    reveal(growing_ctx_ready);
    let tracked (parts, wl, wl_reader, Ghost(before_wl_parts), Ghost(before_wl)) = ctx;
    let tracked (next_parts, meta) = growing_link_and_advance(
        gkey, parts, wl, before_wl_parts, before_wl, wl_reader,
        right, point, word, release, before, after,
        next_life, next_life_reader, next_bound, next_ids.0, next_ids.1, meta_auth, writer, wmeta,
    );
    (spsc_growing(gkey, next_parts), meta)
}

/// Sealed unified SPSC specs and proof helpers shared by [`TaggedSlot`] and [`PointerSlot`].
#[allow(private_bounds, private_interfaces, reason = "internal to the sealed queue protocol")]
pub(in crate::queues) trait SpscSlotSpec<T>: sealed::Sealed + returned::Payload<T> {
    spec fn spsc_claim_history() -> spec_fn(AtomicPointsTo<Self::MarkerWord>) -> ClaimedHistory;

    spec fn spsc_same_item() -> spec_fn(Self::Record, Self::Record) -> bool;

    proof fn spsc_same_item_eq(a: Self::Record, b: Self::Record)
        ensures (Self::spsc_same_item())(a, b) <==> Self::item(a) == Self::item(b);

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

    spec fn spsc_readable_item(readable: Self::FrontReadable) -> T;

    spec fn spsc_parked_front_valid(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        pv: ThreadView,
        entry: ParkedFrontEntry<Self::FrontReadable, Self::Record, Self::MarkerWord>,
    ) -> bool;

    proof fn spsc_parked_front_valid_later(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        earlier: ThreadView,
        later: ThreadView,
        entry: ParkedFrontEntry<Self::FrontReadable, Self::Record, Self::MarkerWord>,
    )
        requires
            Self::spsc_parked_front_valid(slots, registry, fc, earlier, entry),
            later.contains(earlier),
        ensures
            Self::spsc_parked_front_valid(slots, registry, fc, later, entry);

    proof fn spsc_parked_front_facts(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        pv: ThreadView,
        entry: ParkedFrontEntry<Self::FrontReadable, Self::Record, Self::MarkerWord>,
    )
        requires
            Self::spsc_parked_front_valid(slots, registry, fc, pv, entry),
        ensures
            0 <= entry.ticket,
            entry.index < slots.len(),
            entry.index as int == entry.ticket % slots.len() as int,
            entry.point.loc() == slots[entry.index as int].link_location(),
            fc == (FrontClaim {
                slot: entry.point.loc(),
                stamp: entry.message.stamp,
                history: (Self::spsc_claim_history())(entry.point),
            }),
            entry.claim.registry() == registry,
            entry.claim.record().ticket == entry.ticket,
            entry.claim.record().cell == entry.point.loc(),
            Self::item(entry.claim.record().payload) == Self::spsc_readable_item(entry.readable),
            (!entry.was_republished ==> entry.claim.record().message == entry.message),
            entry.message.message.contains(entry.claim.record().message.message),
            entry.claim.ready(entry.message.message),
            (Self::spsc_payload_word())(entry.message.word),
            entry.message.word != Self::link_vacancy(),
            front_history(entry.point, entry.empty_stamp, Self::link_vacancy(), Some(entry.message)),
            sees_latest(entry.point, entry.seen, entry.message.stamp),
            entry.seen.contains(entry.message.message),
            pv.contains(entry.seen);

    proof fn borrow_bounded_front_park<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked park: &'a BoundedFrontPark<Self::FrontReadable, Self::Record, Self::MarkerWord>)
        requires Self::bounded_slots_match(*protocol, slots, key, namespace, reader, writer, initial),
        ensures
            park.namespace() == spsc_front_park_namespace(),
            park.constant().entry_valid == (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<Self::FrontReadable, Self::Record, Self::MarkerWord>|
                Self::spsc_parked_front_valid(slots, Self::protocol_registry(*protocol), fc, pv, entry));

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
                &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
                &&& out.1[i].covers_messages(out.2@[i], out.3@)
            };

    proof fn borrow_bounded_spsc<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked out: (
        &'a SpscShared<Self>,
        &'a SpscRegistry,
        &'a BoundedFrontPark<Self::FrontReadable, Self::Record, Self::MarkerWord>,
    ))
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
            out.0.constant().same_item == Self::spsc_same_item(),
            out.0.constant().registry == Some(out.1.id()),
            out.1.id() == Self::protocol_registry(*protocol),
            Self::spsc_bounded_key_typed(out.0.constant(), slots),
            out.2.namespace() == spsc_front_park_namespace(),
            out.2.constant().park_token == out.0.constant().front_park,
            out.2.constant().entry_valid == (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<Self::FrontReadable, Self::Record, Self::MarkerWord>|
                Self::spsc_parked_front_valid(slots, Self::protocol_registry(*protocol), fc, pv, entry));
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

    /// Atomically stores `LINK` with `Release`, finishes `old_loan`, and deposits the successor handoff
    /// entry + producer's released share of `old_ptr` into `handoff` in one nested invariant step.
    ///
    /// # Safety
    ///
    /// The caller must be the sole producer, have staged the successor chunk, and hold the frozen `LINK` slot.
    #[allow(clippy::too_many_arguments, clippy::type_complexity, reason = "ghost witnesses erase from native Rust")]
    unsafe fn link_spsc<C: returned::Allocation<Self>, X: Objective>(
        core: &C::Queue,
        old_ptr: *mut C,
        tail: i64,
        Tracked(old_loan): Tracked<SpscHandoffLoan<C::OwnedLease>>,
        Tracked(handoff): Tracked<&SpscHandoffTable<C::OwnedLease, LinkPublicationParts<C, Self::MarkerWord>, X, Self>>,
        Tracked(extra): Tracked<X>,
        Tracked(shared): Tracked<&SpscShared<Self>>,
        Tracked(writer): Tracked<&mut SpscWriter>,
        Tracked(wmeta): Tracked<&mut SpscWriterToken<Self>>,
        Tracked(instance): Tracked<SpscTicketInstance>,
        Tracked(right): Tracked<SpscLinkRight>,
        Tracked(staged): Tracked<StagedLink<C>>,
        Ghost(successor): Ghost<AtomicPointsTo<*mut C>>,
        Tracked(next_life): Tracked<SpscLife<Self>>,
        Tracked(next_life_reader): Tracked<SpscLifeReader<Self>>,
        Tracked(next_bound): Tracked<SpscEntryBound>,
        Ghost(next_ids): Ghost<(Loc, Loc)>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    ) -> (published: Tracked<Option<ReleasedSuccessor<C>>>)
        requires
            spsc_link_ready::<T, Self, C, X>(
                core, old_ptr, tail, old_loan, handoff, extra, shared, *old(writer), *old(wmeta),
                instance, right, staged, successor, next_life, next_life_reader, next_bound,
                next_ids, old(view)@, slots,
            ),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress { seen: final(view)@, ..old(writer)@ }),
            final(wmeta).id() == old(wmeta).id(),
            final(wmeta)@ == (GrowingWriterMeta {
                generation: old(wmeta)@.generation + 1,
                life_key: next_life.key,
                instance: next_life.instance,
                entry_bound: next_bound.id(),
                share_id: next_ids.0,
                marker_claim: next_ids.1,
                entered: false,
                growing: true,
                in_flight: None,
                prev_link_view: Some(final(view)@),
            }),
            final(view)@.contains(old(view)@),
            published@ matches Some(rel) ==> {
                &&& rel.valid()
                &&& rel.receipt().order == Ordering::Release
                &&& final(view)@.contains(rel.receipt().message_view)
                &&& rel.receipt().message_view.contains(staged.write().cell.stored_at())
            },
            staged.source().is_some() ==> published@.is_some(),
            staged.source() matches Some((tw, ts, tks, len)) ==> published@ matches Some(rel) && {
                &&& rel.source().0 == tw
                &&& rel.source().1 == ts
                &&& rel.source().2 == tks
                &&& rel.source().3 == len
                &&& rel.successor().cell == staged.write().cell
            },
        opens_invariants any;
}

impl<T> SpscSlotSpec<T> for TaggedSlot<T> {
    closed spec fn spsc_claim_history() -> spec_fn(AtomicPointsTo<u8>) -> ClaimedHistory {
        |point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point))
    }

    closed spec fn spsc_same_item() -> spec_fn(TaggedRecord<T>, TaggedRecord<T>) -> bool {
        |a: TaggedRecord<T>, b: TaggedRecord<T>| a.0.value().value() == b.0.value().value()
    }

    proof fn spsc_same_item_eq(a: TaggedRecord<T>, b: TaggedRecord<T>) {
        returned::expose_tagged_item(a);
        returned::expose_tagged_item(b);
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

    closed spec fn spsc_readable_item(readable: ReadableValue<T>) -> T {
        readable.item()
    }

    closed spec fn spsc_parked_front_valid(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        pv: ThreadView,
        entry: ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>,
    ) -> bool {
        tagged_parked_front_valid(slots, registry, fc, pv, entry)
    }

    proof fn spsc_parked_front_valid_later(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        earlier: ThreadView,
        later: ThreadView,
        entry: ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>,
    ) {
        tagged_parked_front_valid_later(slots, registry, fc, earlier, later, entry);
    }

    proof fn spsc_parked_front_facts(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        pv: ThreadView,
        entry: ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>,
    ) {
        tagged_parked_front_facts(slots, registry, fc, pv, entry);
        expose_tagged_link_constants::<T>(EMPTY);
        expose_tagged_link_words(&slots[entry.index as int], EMPTY);
        returned::expose_tagged_item(entry.claim.record().payload);
    }

    proof fn borrow_bounded_front_park<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked park: &'a BoundedFrontPark<ReadableValue<T>, TaggedRecord<T>, u8>) {
        expose_tagged_protocol_registry(*protocol);
        super::empty_slots::tagged_bounded_slots_match(
            *protocol, slots, key, namespace, reader, writer, initial,
        );
        let tracked park = protocol.borrow_front_park();
        assert(park.constant().entry_valid =~= (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>|
            Self::spsc_parked_front_valid(slots, Self::protocol_registry(*protocol), fc, pv, entry)));
        park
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
    ) -> (tracked out: (
        &'a SpscShared<Self>,
        &'a SpscRegistry,
        &'a BoundedFrontPark<ReadableValue<T>, TaggedRecord<T>, u8>,
    )) {
        expose_tagged_link_constants::<T>(EMPTY);
        expose_tagged_protocol_registry(*protocol);
        super::empty_slots::tagged_bounded_slots_match(
            *protocol, slots, key, namespace, reader, writer, initial,
        );
        let tracked shared = protocol.borrow_slots_physical();
        let tracked registry = protocol.publication_instance();
        let tracked park = protocol.borrow_front_park();
        assert(park.constant().entry_valid =~= (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>|
            Self::spsc_parked_front_valid(slots, Self::protocol_registry(*protocol), fc, pv, entry)));
        (shared, registry, park)
    }
}

impl<T: CompactPointer> SpscSlotSpec<T> for PointerSlot<T> {
    closed spec fn spsc_claim_history() -> spec_fn(AtomicPointsTo<*mut u8>) -> ClaimedHistory {
        |point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))
    }

    closed spec fn spsc_same_item() -> spec_fn(CompactRecord<T>, CompactRecord<T>) -> bool {
        |a: CompactRecord<T>, b: CompactRecord<T>| packed_item(a) == packed_item(b)
    }

    proof fn spsc_same_item_eq(a: CompactRecord<T>, b: CompactRecord<T>) {
        returned::expose_compact_item(a);
        returned::expose_compact_item(b);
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

    closed spec fn spsc_readable_item(readable: CompactRead<T>) -> T {
        readable.item()
    }

    closed spec fn spsc_parked_front_valid(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        pv: ThreadView,
        entry: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>,
    ) -> bool {
        compact_parked_front_valid(slots, registry, fc, pv, entry)
    }

    proof fn spsc_parked_front_valid_later(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        earlier: ThreadView,
        later: ThreadView,
        entry: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>,
    ) {
        compact_parked_front_valid_later(slots, registry, fc, earlier, later, entry);
    }

    proof fn spsc_parked_front_facts(
        slots: Seq<Self>,
        registry: InstanceId,
        fc: FrontClaim,
        pv: ThreadView,
        entry: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>,
    ) {
        compact_parked_front_facts(slots, registry, fc, pv, entry);
        expose_compact_link_constants::<T>(ptr::null_mut());
        expose_compact_link_words(&slots[entry.index as int], ptr::null_mut());
        returned::expose_compact_item(entry.claim.record().payload);
    }

    proof fn borrow_bounded_front_park<'a>(
        tracked protocol: &'a Self::BoundedProtocol,
        slots: Seq<Self>, key: BoundedKey, namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked park: &'a BoundedFrontPark<CompactRead<T>, CompactRecord<T>, *mut u8>) {
        expose_compact_protocol_registry(*protocol);
        super::empty_slots::compact_bounded_slots_match(
            *protocol, slots, key, namespace, reader, writer, initial,
        );
        let tracked park = protocol.borrow_front_park();
        assert(park.constant().entry_valid =~= (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>|
            Self::spsc_parked_front_valid(slots, Self::protocol_registry(*protocol), fc, pv, entry)));
        park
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
    ) -> (tracked out: (
        &'a SpscShared<Self>,
        &'a SpscRegistry,
        &'a BoundedFrontPark<CompactRead<T>, CompactRecord<T>, *mut u8>,
    )) {
        expose_compact_link_constants::<T>(ptr::null_mut());
        expose_compact_protocol_registry(*protocol);
        super::empty_slots::compact_bounded_slots_match(
            *protocol, slots, key, namespace, reader, writer, initial,
        );
        let tracked shared = protocol.borrow_slots_physical();
        let tracked registry = protocol.publication_instance();
        let tracked park = protocol.borrow_front_park();
        assert(park.constant().entry_valid =~= (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>|
            Self::spsc_parked_front_valid(slots, Self::protocol_registry(*protocol), fc, pv, entry)));
        (shared, registry, park)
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
    unsafe fn link_spsc<C: returned::Allocation<Self>, X: Objective>(
        core: &C::Queue,
        old_ptr: *mut C,
        tail: i64,
        _old_loan: Tracked<SpscHandoffLoan<C::OwnedLease>>,
        _handoff: Tracked<&SpscHandoffTable<C::OwnedLease, LinkPublicationParts<C, u8>, X, Self>>,
        _extra: Tracked<X>,
        _shared: Tracked<&SpscShared<Self>>,
        _writer: Tracked<&mut SpscWriter>,
        _wmeta: Tracked<&mut SpscWriterToken<Self>>,
        _instance: Tracked<SpscTicketInstance>,
        _right: Tracked<SpscLinkRight>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Ghost<AtomicPointsTo<*mut C>>,
        _next_life: Tracked<SpscLife<Self>>,
        _next_life_reader: Tracked<SpscLifeReader<Self>>,
        _next_bound: Tracked<SpscEntryBound>,
        _next_ids: Ghost<(Loc, Loc)>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> Tracked<Option<ReleasedSuccessor<C>>> {
        proof_decl! {
            let tracked old_loan = _old_loan.get();
            let tracked handoff = _handoff.get();
            let tracked extra = _extra.get();
            let tracked shared = _shared.get();
            let tracked writer = _writer.get();
            let tracked wmeta = _wmeta.get();
            let tracked instance = _instance.get();
            let tracked right = _right.get();
            let tracked staged = _staged.get();
            let tracked next_life = _next_life.get();
            let tracked next_life_reader = _next_life_reader.get();
            let tracked next_bound = _next_bound.get();
            let ghost next_ids = _next_ids@;
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost before = view@;
            let ghost idx = (writer@.end % (slots.len() as int)) as usize;
            let ghost old_gen = wmeta@.generation;
            let tracked mut out_rel;
        }
        // SAFETY: `old_loan` keeps the producer's share of `old_ptr` live until the LINK Release store.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_owned_slot(core, old_ptr, tail, Tracked(old_loan.borrow().borrow()), Tracked(&*view))
        } };
        verus_exec_expr! {{
            open_atomic_invariant!(handoff.inner() => hstate => {
                open_atomic_invariant!(shared.objective().inner() => spsc => {
                    let tracked ctx;
                    let tracked mut point;
                    let ghost prior;
                    proof {
                        expose_tagged_link_words(slot, LINK);
                        let tracked (pt, extracted_ctx) =
                            growing_extract_word(shared.growing_key(), spsc, writer, wmeta, instance, true);
                        point = pt;
                        ctx = extracted_ctx;
                        prior = point;
                    }
                    let Ghost(release) = slot.state.atomic.store(
                        LINK, Ordering::Release, Tracked(&mut *view), Tracked(&mut point),
                    );
                    proof {
                        let tracked old_released = old_loan.finish();
                        let tracked (publication, released) =
                            published_link(staged, prior, point, LINK, before, view@, release);
                        let tracked (mut meta_auth, mut entries) = open_handoff_table(handoff.constant(), hstate);
                        let tracked (next_spsc, Ghost(meta)) = growing_link_commit(
                            shared.growing_key(), ctx, right, point, prior, LINK, release,
                            before, view@, next_life, next_life_reader, next_bound, next_ids,
                            &mut meta_auth, writer, wmeta,
                        );
                        let tracked pub_parts = publication.pack();
                        assert((handoff.constant().entry_valid)(
                            old_gen, meta, extra, pub_parts, old_released,
                        ));
                        entries.tracked_insert(old_gen, ((extra, pub_parts), old_released));
                        assert(entries.dom() =~= meta_auth@.dom());
                        hstate = close_handoff_table(handoff.constant(), meta_auth, entries);
                        spsc = next_spsc;
                        out_rel = released;
                    }
                });
            });
            Tracked(out_rel)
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
    unsafe fn link_spsc<C: returned::Allocation<Self>, X: Objective>(
        core: &C::Queue,
        old_ptr: *mut C,
        tail: i64,
        _old_loan: Tracked<SpscHandoffLoan<C::OwnedLease>>,
        _handoff: Tracked<
            &SpscHandoffTable<C::OwnedLease, LinkPublicationParts<C, *mut u8>, X, Self>,
        >,
        _extra: Tracked<X>,
        _shared: Tracked<&SpscShared<Self>>,
        _writer: Tracked<&mut SpscWriter>,
        _wmeta: Tracked<&mut SpscWriterToken<Self>>,
        _instance: Tracked<SpscTicketInstance>,
        _right: Tracked<SpscLinkRight>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Ghost<AtomicPointsTo<*mut C>>,
        _next_life: Tracked<SpscLife<Self>>,
        _next_life_reader: Tracked<SpscLifeReader<Self>>,
        _next_bound: Tracked<SpscEntryBound>,
        _next_ids: Ghost<(Loc, Loc)>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> Tracked<Option<ReleasedSuccessor<C>>> {
        proof_decl! {
            let tracked old_loan = _old_loan.get();
            let tracked handoff = _handoff.get();
            let tracked extra = _extra.get();
            let tracked shared = _shared.get();
            let tracked writer = _writer.get();
            let tracked wmeta = _wmeta.get();
            let tracked instance = _instance.get();
            let tracked right = _right.get();
            let tracked staged = _staged.get();
            let tracked next_life = _next_life.get();
            let tracked next_life_reader = _next_life_reader.get();
            let tracked next_bound = _next_bound.get();
            let ghost next_ids = _next_ids@;
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost before = view@;
            let ghost idx = (writer@.end % (slots.len() as int)) as usize;
            let ghost old_gen = wmeta@.generation;
            let tracked mut out_rel;
        }
        // Strict provenance: the marker is the null pointer moved to the LINK address.
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        // SAFETY: `old_loan` keeps the producer's share of `old_ptr` live until the LINK Release store.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_owned_slot(core, old_ptr, tail, Tracked(old_loan.borrow().borrow()), Tracked(&*view))
        } };
        verus_exec_expr! {{
            open_atomic_invariant!(handoff.inner() => hstate => {
                open_atomic_invariant!(shared.objective().inner() => spsc => {
                    let tracked ctx;
                    let tracked mut point;
                    let ghost prior;
                    proof {
                        expose_compact_link_words(slot, marker);
                        let tracked (pt, extracted_ctx) =
                            growing_extract_word(shared.growing_key(), spsc, writer, wmeta, instance, true);
                        point = pt;
                        ctx = extracted_ctx;
                        prior = point;
                    }
                    let Ghost(release) = slot.ptr.atomic.store(
                        marker, Ordering::Release, Tracked(&mut *view), Tracked(&mut point),
                    );
                    proof {
                        let tracked old_released = old_loan.finish();
                        let tracked (publication, released) =
                            published_link(staged, prior, point, marker, before, view@, release);
                        let tracked (mut meta_auth, mut entries) = open_handoff_table(handoff.constant(), hstate);
                        let tracked (next_spsc, Ghost(meta)) = growing_link_commit(
                            shared.growing_key(), ctx, right, point, prior, marker, release,
                            before, view@, next_life, next_life_reader, next_bound, next_ids,
                            &mut meta_auth, writer, wmeta,
                        );
                        let tracked pub_parts = publication.pack();
                        assert((handoff.constant().entry_valid)(
                            old_gen, meta, extra, pub_parts, old_released,
                        ));
                        entries.tracked_insert(old_gen, ((extra, pub_parts), old_released));
                        assert(entries.dom() =~= meta_auth@.dom());
                        hstate = close_handoff_table(handoff.constant(), meta_auth, entries);
                        spsc = next_spsc;
                        out_rel = released;
                    }
                });
            });
            Tracked(out_rel)
        }}
    }
}

verus! {

/// Unfolds all sealed [`SpscSlotSpec`] predicates for [`TaggedSlot`] within `crate::queues::chunk`.
pub(super) proof fn expose_tagged_spsc_spec<T>(slots: Seq<TaggedSlot<T>>)
    ensures
        TaggedSlot::<T>::spsc_claim_history()
            == (|point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point))),
        forall |a: AtomicPointsTo<u8>, b: AtomicPointsTo<u8>|
            #![trigger (TaggedSlot::<T>::spsc_claim_history())(a), (TaggedSlot::<T>::spsc_claim_history())(b)]
            (TaggedSlot::<T>::spsc_claim_history())(a) == (TaggedSlot::<T>::spsc_claim_history())(b) ==> a == b,
        TaggedSlot::<T>::spsc_link_word() == LINK,
        TaggedSlot::<T>::spsc_payload_word() == tagged_payload_word(),
        TaggedSlot::<T>::spsc_vacant(slots)
            == (|i: usize, v: TaggedVacancy<T>, seen: ThreadView| tagged_vacancy(slots, i, v, seen)),
        TaggedSlot::<T>::spsc_records(slots)
            == (|i: usize, rec: Option<TaggedRecord<T>>, point: AtomicPointsTo<u8>, msg: FrontMessage<u8>|
                rec matches Some(r) && tagged_records(slots, i, r, point, msg)),
        TaggedSlot::<T>::spsc_same_item()
            == (|a: TaggedRecord<T>, b: TaggedRecord<T>| a.0.value().value() == b.0.value().value()),
        forall |r: ReadableValue<T>| #[trigger] TaggedSlot::<T>::spsc_readable_item(r) == r.item(),
        forall |reg: InstanceId, fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<ReadableValue<T>, TaggedRecord<T>, u8>|
            #[trigger] TaggedSlot::<T>::spsc_parked_front_valid(slots, reg, fc, pv, entry)
                == tagged_parked_front_valid(slots, reg, fc, pv, entry),
        forall |key: PhysicalKey<TaggedRecord<T>, TaggedVacancy<T>, u8>|
            #[trigger] TaggedSlot::<T>::spsc_bounded_key_typed(key, slots) == ({
                &&& key.vacancy == EMPTY
                &&& key.payload == tagged_payload_word()
                &&& key.window.cells == physical_cells(slots, |slot: TaggedSlot<T>| slot.bounded_word())
                &&& key.records == (|i: usize, r: TaggedRecord<T>, p: AtomicPointsTo<u8>, m: FrontMessage<u8>|
                    tagged_records(slots, i, r, p, m))
                &&& key.vacant == (|i: usize, v: TaggedVacancy<T>, s: ThreadView| tagged_vacancy(slots, i, v, s))
            }),
{}

/// Unfolds all sealed [`SpscSlotSpec`] predicates for [`PointerSlot`] within `crate::queues::chunk`.
pub(super) proof fn expose_compact_spsc_spec<T: CompactPointer>(slots: Seq<PointerSlot<T>>)
    ensures
        PointerSlot::<T>::spsc_claim_history()
            == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
        forall |a: AtomicPointsTo<*mut u8>, b: AtomicPointsTo<*mut u8>|
            #![trigger (PointerSlot::<T>::spsc_claim_history())(a), (PointerSlot::<T>::spsc_claim_history())(b)]
            (PointerSlot::<T>::spsc_claim_history())(a) == (PointerSlot::<T>::spsc_claim_history())(b) ==> a == b,
        PointerSlot::<T>::spsc_link_word() == ptr::null_mut::<u8>().with_addr(LINK_ADDRESS),
        PointerSlot::<T>::spsc_payload_word() == compact_payload_word(),
        PointerSlot::<T>::spsc_vacant(slots)
            == (|_i: usize, _v: (), _seen: ThreadView| true),
        PointerSlot::<T>::spsc_records(slots)
            == (|i: usize, rec: Option<CompactRecord<T>>, point: AtomicPointsTo<*mut u8>, msg: FrontMessage<*mut u8>|
                rec matches Some(r) && compact_records(slots, i, r, point, msg)),
        PointerSlot::<T>::spsc_same_item()
            == (|a: CompactRecord<T>, b: CompactRecord<T>| packed_item(a) == packed_item(b)),
        forall |r: CompactRead<T>| #[trigger] PointerSlot::<T>::spsc_readable_item(r) == r.item(),
        forall |reg: InstanceId, fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<CompactRead<T>, CompactRecord<T>, *mut u8>|
            #[trigger] PointerSlot::<T>::spsc_parked_front_valid(slots, reg, fc, pv, entry)
                == compact_parked_front_valid(slots, reg, fc, pv, entry),
        forall |key: PhysicalKey<CompactRecord<T>, (), *mut u8>|
            #[trigger] PointerSlot::<T>::spsc_bounded_key_typed(key, slots) == ({
                &&& key.vacancy == ptr::null_mut::<u8>()
                &&& key.payload == compact_payload_word()
                &&& key.window.cells == physical_cells(slots, |slot: PointerSlot<T>| slot.bounded_word())
                &&& key.records == (|i: usize, r: CompactRecord<T>, p: AtomicPointsTo<*mut u8>, m: FrontMessage<*mut u8>|
                    compact_records(slots, i, r, p, m))
                &&& key.vacant == (|_i: usize, _v: (), _s: ThreadView| true)
            }),
{}

} // verus!
