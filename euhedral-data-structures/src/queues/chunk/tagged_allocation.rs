// verus: proven
//! Allocation and exact initial permissions for native tagged slots.

use super::{TaggedSlot, boxed_storage::box_tagged_slots};
use crate::collections::vec_support::{vec_push_reserved, vec_with_capacity};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::FrontClaim;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadFloor;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::initialization::prepare_with_front;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    Cells, ClaimedHistory, PhysicalInvariant, PhysicalReader, ReaderProgress,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::covers_head_message;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::PublicationInstance;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::Objective;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{EMPTY, FULL};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewAt;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::pcell_maybe_uninit::PointsTo;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[allow(dead_code, reason = "proof-only alias for tagged link cell permission")]
pub(super) type TaggedLinkCell<T> = PointsTo<T>;

pub(in crate::queues) type TaggedInitialization<T> = (Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>, ViewSeen);

pub(in crate::queues) closed spec fn initialized_tagged<T>(
    slots: Seq<TaggedSlot<T>>, init: Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>, view: ThreadView,
) -> bool {
    &&& forall|index: usize| #[trigger] init.contains_key(index) <==> index < slots.len()
    &&& forall|index: usize| index < slots.len() ==> {
        let (permission, tag, ready) = #[trigger] init[index];
        let slot = slots[index as int];
        &&& permission.id() == slot.value.id()
        &&& permission.is_uninit()
        &&& tag.loc() == slot.state.loc()
        &&& tag.hist().is_singleton(ready@.0, (EMPTY, ready@.1))
        &&& sees_latest(tag, ready@.1, ready@.0)
        &&& view.contains(ready@.1)
    }
}

proof fn unpack_tagged_prefix<T>(
    slots: Seq<TaggedSlot<T>>,
    tracked init: &mut Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>,
    tracked view: ViewSeen,
    k: usize,
) -> (tracked out: (
    Map<usize, ViewAt<PointsTo<T>>>,
    Map<usize, AtomicPointsTo<u8>>,
    Ghost<Map<usize, nat>>,
    ViewSeen,
))
    requires
        k <= slots.len() <= usize::MAX,
        forall|i: usize| #[trigger] old(init).contains_key(i) <==> i < k,
        forall|i: usize| i < k ==> {
            let (permission, tag, ready) = #[trigger] old(init)[i];
            let slot = slots[i as int];
            &&& permission.id() == slot.value.id()
            &&& permission.is_uninit()
            &&& tag.loc() == slot.state.loc()
            &&& tag.hist().is_singleton(ready@.0, (EMPTY, ready@.1))
            &&& sees_latest(tag, ready@.1, ready@.0)
            &&& view@.contains(ready@.1)
        },
    ensures
        out.3@.contains(view@),
        forall|i: usize| #[trigger] out.0.contains_key(i) <==> i < k,
        forall|i: usize| #[trigger] out.1.contains_key(i) <==> i < k,
        forall|i: usize| #[trigger] out.2@.contains_key(i) <==> i < k,
        forall|i: usize| #![trigger out.0[i]] #![trigger out.1[i]] i < k ==> {
            let slot = slots[i as int];
            &&& out.0[i].value().id() == slot.value.id()
            &&& out.0[i].value().is_uninit()
            &&& out.3@.contains(out.0[i].thread_view())
            &&& out.1[i].loc() == slot.state.loc()
            &&& out.1[i].hist().is_singleton(out.2@[i], (EMPTY, out.1[i].hist().thread_view(out.2@[i])))
            &&& crate::queues::verus::front_history::front_history(out.1[i], out.2@[i], EMPTY, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(out.1[i], out.3@, out.2@[i])
            &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
            &&& sees_latest(out.1[i], out.1[i].hist().thread_view(out.2@[i]), out.2@[i])
        },
    decreases k,
{
    if k == 0 {
        ThreadView::contains_refl(view@);
        (Map::tracked_empty(), Map::tracked_empty(), Ghost(Map::empty()), view)
    } else {
        let last = (k - 1) as usize;
        let tracked (perm, tag, Ghost(ready)) = init.tracked_remove(last);
        let tracked (mut cells, mut points, Ghost(mut empties), prefix_seen) =
            unpack_tagged_prefix(slots, init, view, last);
        let ghost prev_cells = cells;
        let ghost prev_points = points;
        let ghost prev_empties = empties;
        let tracked (wrapped, joined) = ViewAt::new_incl(perm, prefix_seen);
        ThreadView::contains_trans(joined@, prefix_seen@, view@);
        ThreadView::contains_trans(joined@, view@, ready.1);
        tag.get_timestamp_monotonic(joined@, ready.1);
        assert(crate::queues::verus::front_history::front_history(tag, ready.0, EMPTY, None));
        cells.tracked_insert(last, wrapped);
        points.tracked_insert(last, tag);
        empties = empties.insert(last, ready.0);
        assert forall|i: usize| #![trigger cells[i]] #![trigger points[i]] i < k implies {
            let slot = slots[i as int];
            &&& cells[i].value().id() == slot.value.id()
            &&& cells[i].value().is_uninit()
            &&& joined@.contains(cells[i].thread_view())
            &&& points[i].loc() == slot.state.loc()
            &&& points[i].hist().is_singleton(empties[i], (EMPTY, points[i].hist().thread_view(empties[i])))
            &&& crate::queues::verus::front_history::front_history(points[i], empties[i], EMPTY, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(points[i], joined@, empties[i])
            &&& joined@.contains(points[i].hist().thread_view(empties[i]))
            &&& sees_latest(points[i], points[i].hist().thread_view(empties[i]), empties[i])
        } by {
            if i < last {
                assert(cells[i] == prev_cells[i]);
                assert(points[i] == prev_points[i]);
                assert(empties[i] == prev_empties[i]);
                ThreadView::contains_trans(joined@, prefix_seen@, prev_cells[i].thread_view());
                ThreadView::contains_trans(
                    joined@,
                    prefix_seen@,
                    prev_points[i].hist().thread_view(prev_empties[i]),
                );
                prev_points[i].get_timestamp_monotonic(joined@, prefix_seen@);
            } else {
                ThreadView::contains_refl(joined@);
            }
        };
        (cells, points, Ghost(empties), joined)
    }
}

pub(super) proof fn unpack_tagged_initial<T>(
    slots: Seq<TaggedSlot<T>>,
    tracked init: TaggedInitialization<T>,
) -> (tracked out: (
    Map<usize, ViewAt<PointsTo<T>>>,
    Map<usize, AtomicPointsTo<u8>>,
    Ghost<Map<usize, nat>>,
    ViewSeen,
))
    requires
        slots.len() <= usize::MAX,
        initialized_tagged(slots, init.0, init.1@),
    ensures
        out.3@.contains(init.1@),
        forall|i: usize| #[trigger] out.0.contains_key(i) <==> i < slots.len(),
        forall|i: usize| #[trigger] out.1.contains_key(i) <==> i < slots.len(),
        forall|i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots.len(),
        forall|i: usize| #![trigger out.0[i]] #![trigger out.1[i]] i < slots.len() ==> {
            let slot = slots[i as int];
            &&& out.0[i].value().id() == slot.value.id()
            &&& out.0[i].value().is_uninit()
            &&& out.3@.contains(out.0[i].thread_view())
            &&& out.1[i].loc() == slot.state.loc()
            &&& out.1[i].hist().is_singleton(out.2@[i], (EMPTY, out.1[i].hist().thread_view(out.2@[i])))
            &&& crate::queues::verus::front_history::front_history(out.1[i], out.2@[i], EMPTY, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(out.1[i], out.3@, out.2@[i])
            &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
            &&& sees_latest(out.1[i], out.1[i].hist().thread_view(out.2@[i]), out.2@[i])
        },
{
    let tracked (mut map, view) = init;
    unpack_tagged_prefix(slots, &mut map, view, slots.len() as usize)
}

proof fn repack_tagged_prefix<T>(
    slots: Seq<TaggedSlot<T>>,
    tracked cells: &mut Map<usize, ViewAt<PointsTo<T>>>,
    tracked points: &mut Map<usize, AtomicPointsTo<u8>>,
    empties: Map<usize, nat>,
    tracked view: ViewSeen,
    k: usize,
) -> (tracked out: Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>)
    requires
        k <= slots.len() <= usize::MAX,
        forall|i: usize| #[trigger] old(cells).contains_key(i) <==> i < k,
        forall|i: usize| #[trigger] old(points).contains_key(i) <==> i < k,
        forall|i: usize| i < k ==> #[trigger] empties.contains_key(i),
        forall|i: usize| #![trigger old(cells)[i]] #![trigger old(points)[i]] i < k ==> {
            let slot = slots[i as int];
            &&& old(cells)[i].value().id() == slot.value.id()
            &&& old(cells)[i].value().is_uninit()
            &&& view@.contains(old(cells)[i].thread_view())
            &&& old(points)[i].loc() == slot.state.loc()
            &&& old(points)[i].hist().contains_timestamp(empties[i])
            &&& old(points)[i].hist().is_singleton(
                empties[i],
                (EMPTY, old(points)[i].hist().thread_view(empties[i])),
            )
            &&& view@.contains(old(points)[i].hist().thread_view(empties[i]))
            &&& sees_latest(old(points)[i], old(points)[i].hist().thread_view(empties[i]), empties[i])
        },
    ensures
        forall|i: usize| #[trigger] out.contains_key(i) <==> i < k,
        forall|i: usize| i < k ==> {
            let (permission, tag, ready) = #[trigger] out[i];
            let slot = slots[i as int];
            &&& permission.id() == slot.value.id()
            &&& permission.is_uninit()
            &&& tag.loc() == slot.state.loc()
            &&& tag.hist().is_singleton(ready@.0, (EMPTY, ready@.1))
            &&& sees_latest(tag, ready@.1, ready@.0)
            &&& view@.contains(ready@.1)
        },
    decreases k,
{
    if k == 0 {
        Map::tracked_empty()
    } else {
        let last = (k - 1) as usize;
        let tracked cell = cells.tracked_remove(last);
        let tracked tag = points.tracked_remove(last);
        let tracked mut rest = repack_tagged_prefix(slots, cells, points, empties, view, last);
        let tracked perm = cell.into_inner(view);
        let ghost stamp = empties[last];
        let ghost ready_view = tag.hist().thread_view(stamp);
        rest.tracked_insert(last, (perm, tag, Ghost((stamp, ready_view))));
        rest
    }
}

pub(super) open spec fn unpacked_tagged<T>(
    slots: Seq<TaggedSlot<T>>,
    cells: Map<usize, ViewAt<PointsTo<T>>>,
    points: Map<usize, AtomicPointsTo<u8>>,
    empties: Map<usize, nat>,
    view: ThreadView,
) -> bool {
    &&& forall|i: usize| #[trigger] cells.contains_key(i) <==> i < slots.len()
    &&& forall|i: usize| #[trigger] points.contains_key(i) <==> i < slots.len()
    &&& forall|i: usize| #[trigger] empties.contains_key(i) <==> i < slots.len()
    &&& forall|i: usize| #![trigger cells[i]] #![trigger points[i]] i < slots.len() ==> {
        let slot = slots[i as int];
        &&& cells[i].value().id() == slot.value.id()
        &&& cells[i].value().is_uninit()
        &&& view.contains(cells[i].thread_view())
        &&& points[i].loc() == slot.state.loc()
        &&& points[i].hist().contains_timestamp(empties[i])
        &&& points[i].hist().is_singleton(
            empties[i],
            (EMPTY, points[i].hist().thread_view(empties[i])),
        )
        &&& view.contains(points[i].hist().thread_view(empties[i]))
        &&& sees_latest(points[i], points[i].hist().thread_view(empties[i]), empties[i])
    }
}

pub(super) proof fn repack_tagged_initial<T>(
    slots: Seq<TaggedSlot<T>>,
    tracked unpacked: (
        Map<usize, ViewAt<PointsTo<T>>>,
        Map<usize, AtomicPointsTo<u8>>,
        Ghost<Map<usize, nat>>,
        ViewSeen,
    ),
) -> (tracked init: TaggedInitialization<T>)
    requires
        slots.len() <= usize::MAX,
        unpacked_tagged(slots, unpacked.0, unpacked.1, unpacked.2@, unpacked.3@),
    ensures
        initialized_tagged(slots, init.0, init.1@),
        init.1@ == unpacked.3@,
{
    let tracked (mut cells, mut points, Ghost(empties), view) = unpacked;
    let tracked map = repack_tagged_prefix(slots, &mut cells, &mut points, empties, view, slots.len() as usize);
    (map, view)
}



/// The payload permission of the slot whose link word is being cleared.
pub(in crate::queues::chunk) type LinkPayload<T> = PointsTo<T>;

/// The right to one vacant slot: its payload permission and its latest EMPTY word.
pub(in crate::queues) type TaggedVacantSlot<T> = (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>);

pub(in crate::queues) closed spec fn tagged_entry_vacant<T>(
    slot: TaggedSlot<T>, entry: (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>), view: ThreadView,
) -> bool {
    let (payload, point, clear) = entry;
    &&& payload.id() == slot.value.id() && payload.is_uninit()
    &&& point.loc() == slot.state.loc()
    &&& point.hist().get_value(clear@.0) == Some(EMPTY)
    &&& sees_latest(point, clear@.1, clear@.0)
    &&& view.contains(clear@.1)
    &&& clear@.1.contains(point.hist().thread_view(clear@.0))
}

pub(in crate::queues::chunk) proof fn prove_tagged_entry_vacant<T>(
    slot: TaggedSlot<T>,
    entry: (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>),
    view: ThreadView,
)
    requires
        entry.0.id() == slot.value.id(),
        entry.0.is_uninit(),
        entry.1.loc() == slot.state.loc(),
        entry.1.hist().get_value(entry.2@.0) == Some(EMPTY),
        sees_latest(entry.1, entry.2@.1, entry.2@.0),
        view.contains(entry.2@.1),
        entry.2@.1.contains(entry.1.hist().thread_view(entry.2@.0)),
    ensures
        tagged_entry_vacant(slot, entry, view),
{}

/// Every physical slot owns its latest EMPTY word and its uninitialized payload.
pub(in crate::queues) closed spec fn vacant_tagged<T>(
    slots: Seq<TaggedSlot<T>>, vacancy: TaggedInitialization<T>,
) -> bool {
    &&& forall |i: usize| #[trigger] vacancy.0.contains_key(i) <==> i < slots.len()
    &&& forall |i: usize| i < slots.len() ==> tagged_entry_vacant(slots[i as int], #[trigger] vacancy.0[i], vacancy.1@)
}

/// Every freshly initialized tagged chunk is already vacant.
pub(in crate::queues) proof fn initialized_tagged_is_vacant<T>(
    slots: Seq<TaggedSlot<T>>, init: TaggedInitialization<T>,
)
    requires initialized_tagged(slots, init.0, init.1@),
    ensures vacant_tagged(slots, init),
{
    assert forall |i: usize| i < slots.len() implies
        tagged_entry_vacant(slots[i as int], #[trigger] init.0[i], init.1@) by {
        let (_permission, tag, ready) = init.0[i];
        ThreadView::contains_refl(ready@.1);
        assert(tag.hist().get_value(ready@.0) == Some(EMPTY));
        assert(tag.hist().thread_view(ready@.0) == ready@.1);
    };
}

/// Every physical slot but the one at `index` is vacant; that slot is absent.
pub(in crate::queues) closed spec fn vacant_tagged_but<T>(
    slots: Seq<TaggedSlot<T>>, rest: TaggedInitialization<T>, index: usize,
) -> bool {
    &&& forall |i: usize| #[trigger] rest.0.contains_key(i) <==> (i < slots.len() && i != index)
    &&& forall |i: usize| i < slots.len() && i != index ==>
        tagged_entry_vacant(slots[i as int], #[trigger] rest.0[i], rest.1@)
}

/// Every physical slot outside `excluded` is vacant; the excluded slots are absent.
pub(in crate::queues::chunk) closed spec fn vacant_tagged_except<T>(
    slots: Seq<TaggedSlot<T>>, rest: TaggedInitialization<T>, excluded: spec_fn(usize) -> bool,
) -> bool {
    &&& forall |i: usize| #[trigger] rest.0.contains_key(i) <==> (i < slots.len() && !excluded(i))
    &&& forall |i: usize| i < slots.len() && !excluded(i) ==>
        tagged_entry_vacant(slots[i as int], #[trigger] rest.0[i], rest.1@)
}

/// Nothing is vacant yet: every slot below the length is excluded.
pub(in crate::queues::chunk) proof fn no_tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, tracked seen: ViewSeen,
) -> (tracked rest: TaggedInitialization<T>)
    ensures vacant_tagged_except(slots, rest, (|i: usize| i < slots.len())), rest.1@ == seen@,
{
    let tracked map = Map::<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>::tracked_empty();
    (map, seen)
}

/// A slot leaves the excluded set once its payload and its latest EMPTY word are returned.
pub(in crate::queues::chunk) proof fn add_tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, tracked rest: TaggedInitialization<T>, excluded: spec_fn(usize) -> bool, index: usize,
    tracked payload: PointsTo<T>, tracked tag: AtomicPointsTo<u8>, stamp: nat, tracked seen: ViewSeen,
) -> (tracked more: TaggedInitialization<T>)
    requires
        vacant_tagged_except(slots, rest, excluded), index < slots.len(), excluded(index),
        payload.id() == slots[index as int].value.id(), payload.is_uninit(),
        tag.loc() == slots[index as int].state.loc(), tag.hist().get_value(stamp) == Some(EMPTY),
        sees_latest(tag, seen@, stamp), seen@.contains(rest.1@),
        seen@.contains(tag.hist().thread_view(stamp)),
    ensures
        vacant_tagged_except(slots, more, |i: usize| excluded(i) && i != index),
        more.1@ == seen@,
{
    let tracked (mut map, view) = rest;
    let tracked joined = seen;
    let ghost old_view = view@;
    map.tracked_insert(index, (payload, tag, Ghost((stamp, seen@))));
    assert forall |i: usize| i < slots.len() && !(excluded(i) && i != index) implies
        tagged_entry_vacant(slots[i as int], #[trigger] map[i], joined@) by {
        if i != index {
            ThreadView::contains_trans(joined@, old_view, map[i].2@.1);
        }
    };
    assert forall |i: usize| #[trigger] map.contains_key(i) <==>
        (i < slots.len() && !(excluded(i) && i != index)) by {};
    (map, joined)
}

/// With one excluded slot, the exclusion is the completion lemma's "all but `index`".
pub(in crate::queues::chunk) proof fn vacancy_but_one<T>(
    slots: Seq<TaggedSlot<T>>, rest: TaggedInitialization<T>, excluded: spec_fn(usize) -> bool, index: usize,
)
    requires vacant_tagged_except(slots, rest, excluded), forall |i: usize| #[trigger] excluded(i) <==> i == index,
    ensures vacant_tagged_but(slots, rest, index),
{
    assert forall |i: usize| #[trigger] rest.0.contains_key(i) <==> (i < slots.len() && i != index) by {};
}

/// The slot at `index` joins the vacant ones once its link word is cleared to its latest EMPTY.
pub(in crate::queues::chunk) proof fn complete_tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, tracked rest: TaggedInitialization<T>, index: usize,
    tracked payload: PointsTo<T>, tracked tag: AtomicPointsTo<u8>, stamp: nat, tracked seen: ViewSeen,
) -> (tracked full: TaggedInitialization<T>)
    requires
        vacant_tagged_but(slots, rest, index), index < slots.len(),
        payload.id() == slots[index as int].value.id(), payload.is_uninit(),
        tag.loc() == slots[index as int].state.loc(), tag.hist().get_value(stamp) == Some(EMPTY),
        sees_latest(tag, seen@, stamp), seen@.contains(rest.1@),
        seen@.contains(tag.hist().thread_view(stamp)),
    ensures
        vacant_tagged(slots, full), full.1@ == seen@,
{
    let tracked (mut map, view) = rest;
    let tracked joined = seen;
    let ghost old_view = view@;
    let ghost entry = (payload, tag, Ghost((stamp, seen@)));
    map.tracked_insert(index, (payload, tag, Ghost((stamp, seen@))));
    assert forall |i: usize| i < slots.len() implies
        tagged_entry_vacant(slots[i as int], #[trigger] map[i], joined@) by {
        if i != index {
            ThreadView::contains_trans(joined@, old_view, map[i].2@.1);
        }
    };
    assert forall |i: usize| #[trigger] map.contains_key(i) <==> i < slots.len() by {};
    (map, joined)
}

/// The vacant rights of every slot but `index`, with the view they are seen under, form the remainder.
pub(in crate::queues::chunk) proof fn assemble_tagged_but<T>(
    slots: Seq<TaggedSlot<T>>, tracked vacant: Map<usize, TaggedVacantSlot<T>>, tracked seen: ViewSeen, index: usize,
) -> (tracked rest: TaggedInitialization<T>)
    requires
        forall |i: usize| #[trigger] vacant.contains_key(i) <==> (i < slots.len() && i != index),
        forall |i: usize| i < slots.len() && i != index ==> tagged_entry_vacant(slots[i as int], #[trigger] vacant[i], seen@),
    ensures vacant_tagged_but(slots, rest, index), rest.1@ == seen@,
{
    (vacant, seen)
}

/// The parts of one vacant slot: its payload permission, its link word and the stamp of the latest empty write.
pub(in crate::queues::chunk) proof fn tagged_slot_parts<T>(
    slot: TaggedSlot<T>, tracked entry: TaggedVacantSlot<T>, seen: ThreadView,
) -> (tracked parts: (PointsTo<T>, AtomicPointsTo<u8>, Ghost<nat>))
    requires tagged_entry_vacant(slot, entry, seen),
    ensures
        parts.0.id() == slot.value.id(), parts.0.is_uninit(),
        parts.1.loc() == slot.state.loc(), parts.1.hist().get_value(parts.2@) == Some(EMPTY),
        parts.1.hist().is_max_timestamp(parts.2@), parts.1.get_timestamp(seen).is_some(),
        parts.2@ <= parts.1.get_timestamp(seen).unwrap(),
        seen.contains(parts.1.hist().thread_view(parts.2@)),
{
    let tracked (payload, point, clear) = entry;
    ThreadView::contains_trans(seen, clear@.1, point.hist().thread_view(clear@.0));
    point.get_timestamp_monotonic(seen, clear@.1);
    (payload, point, Ghost(clear@.0))
}

/// The vacant right of the slot at `index` leaves a vacant chunk.
pub(in crate::queues::chunk) proof fn take_tagged_slot<T>(
    slots: Seq<TaggedSlot<T>>, tracked full: TaggedInitialization<T>, index: usize,
) -> (tracked taken: (TaggedInitialization<T>, TaggedVacantSlot<T>))
    requires vacant_tagged(slots, full), index < slots.len(),
    ensures
        vacant_tagged_but(slots, taken.0, index), taken.0.1@ == full.1@,
        tagged_entry_vacant(slots[index as int], taken.1, full.1@),
{
    let tracked (mut map, view) = full;
    let tracked slot = map.tracked_remove(index);
    assert forall |i: usize| #[trigger] map.contains_key(i) <==> (i < slots.len() && i != index) by {};
    (( map, view), slot)
}

pub(in crate::queues::chunk) proof fn initial_tagged_vacancies<T>(
    slots: Seq<TaggedSlot<T>>, initial: TaggedInitialization<T>,
)
    requires initialized_tagged(slots, initial.0, initial.1@),
    ensures vacant_tagged(slots, initial),
{
    assert forall |i: usize| i < slots.len() implies {
        let (_, point, ready) = #[trigger] initial.0[i];
        point.hist().get_value(ready@.0) == Some(EMPTY)
    } by {
        let (_, point, ready) = initial.0[i];
        assert(point.hist().is_singleton(ready@.0, (EMPTY, ready@.1)));
    };
}

pub(in crate::queues::chunk) proof fn project_tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, vacancy: TaggedInitialization<T>, index: usize,
)
    requires vacant_tagged(slots, vacancy), index < slots.len(),
    ensures
        vacancy.0.contains_key(index),
        vacancy.0[index].0.id() == slots[index as int].value.id(),
        vacancy.0[index].0.is_uninit(),
        vacancy.0[index].1.loc() == slots[index as int].state.loc(),
        vacancy.0[index].1.hist().get_value(vacancy.0[index].2@.0) == Some(EMPTY),
        sees_latest(vacancy.0[index].1, vacancy.1@, vacancy.0[index].2@.0),
{
    vacancy.0[index].1.get_timestamp_monotonic(vacancy.1@, vacancy.0[index].2@.1);
}

pub(in crate::queues::chunk) proof fn project_initial_tag<T>(
    slots: Seq<TaggedSlot<T>>, initial: TaggedInitialization<T>, index: usize,
)
    requires initialized_tagged(slots, initial.0, initial.1@), index < slots.len(),
    ensures
        initial.0.contains_key(index),
        initial.0[index].0.is_uninit(),
        initial.0[index].0.id() == slots[index as int].value.id(),
        initial.1@.contains(initial.0[index].2@.1),
        initial.0[index].1.loc() == slots[index as int].state.loc(),
        initial.0[index].1.hist().is_singleton(initial.0[index].2@.0, (EMPTY, initial.0[index].2@.1)),
        sees_latest(initial.0[index].1, initial.1@, initial.0[index].2@.0),
{
    initial.0[index].1.get_timestamp_monotonic(initial.1@, initial.0[index].2@.1);
}

pub(in crate::queues) closed spec fn tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, value: ViewAt<PointsTo<T>>, seen: ThreadView,
) -> bool {
    &&& index < slots.len()
    &&& value.value().id() == slots[index as int].value.id()
    &&& value.value().is_uninit()
    &&& seen.contains(value.thread_view())
}


pub(in crate::queues::chunk) proof fn tagged_vacancy_later<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, value: ViewAt<PointsTo<T>>, before: ThreadView, after: ThreadView,
)
    requires tagged_vacancy(slots, index, value, before), after.contains(before),
    ensures tagged_vacancy(slots, index, value, after),
{
    ThreadView::contains_trans(after, before, value.thread_view());
}

pub(in crate::queues::chunk) proof fn match_tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, value: ViewAt<PointsTo<T>>, floor: ThreadView,
)
    requires
        index < slots.len(),
        value.value().id() == slots[index as int].value.id(),
        value.value().is_uninit(), floor.contains(value.thread_view()),
    ensures tagged_vacancy(slots, index, value, floor),
{}

/// Recovers the original vacant value permission under its retirement or initialization view.
pub(in crate::queues::chunk) proof fn take_tagged_vacancy<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, tracked value: ViewAt<PointsTo<T>>,
    floor: ThreadView, tracked seen: ViewSeen,
) -> (tracked permission: PointsTo<T>)
    requires tagged_vacancy(slots, index, value, floor), seen@.contains(floor),
    ensures
        permission == value.value(), permission.is_uninit(),
        permission.id() == slots[index as int].value.id(),
{
    ThreadView::contains_trans(seen@, floor, value.thread_view());
    value.into_inner(seen)
}

/// Separates the real atomic histories from the uninitialized value permissions.
proof fn split_tagged<T>(
    tracked original: Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>,
    len: usize, tracked seen: ViewSeen,
) -> (tracked out: (Map<usize, ViewAt<PointsTo<T>>>, Cells<u8>, ViewSeen))
    requires forall |i: usize| #[trigger] original.contains_key(i) <==> i < len,
    ensures
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < len,
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < len,
        forall |i: usize| i < len ==> (#[trigger] out.0[i]).value() == original[i].0
            && out.2@.contains(out.0[i].thread_view()),
        out.2@.contains(seen@),
        forall |i: usize| i < len ==> #[trigger] out.1[i] == (original[i].1, original[i].2),
    decreases len,
{
    if len == 0 {
        (Map::tracked_empty(), Map::tracked_empty(), seen)
    } else {
        let last = (len - 1) as usize;
        let tracked mut remaining = original;
        let tracked (value, tag, receipt) = remaining.tracked_remove(last);
        assert forall |i: usize| #[trigger] remaining.contains_key(i) <==> i < last by {
            assert(original.contains_key(i) <==> i < len);
        };
        let ghost prefix = remaining;
        let tracked (mut values, mut histories, prefix_seen) = split_tagged(remaining, last, seen);
        let tracked (vacant, joined) = ViewAt::new_incl(value, prefix_seen);
        let ghost prior_values = values;
        let ghost prior_histories = histories;
        values.tracked_insert(last, vacant);
        histories.tracked_insert(last, (tag, receipt));
        assert forall |i: usize| i < len implies (#[trigger] values[i]).value() == original[i].0
            && joined@.contains(values[i].thread_view()) by {
            if i != last {
                assert(prefix[i] == original[i]);
                assert(prior_values[i].value() == prefix[i].0);
            } else {
                assert(values[i] == vacant && vacant.value() == original[last].0);
            }
        };
        assert forall |i: usize| i < len implies #[trigger] histories[i] == (original[i].1, original[i].2) by {
            if i != last {
                assert(prefix[i] == original[i]);
                assert(prior_histories[i] == (prefix[i].1, prefix[i].2));
            } else {
                assert(histories[i] == (tag, receipt));
            }
        };
        (values, histories, joined)
    }
}

proof fn extract_tagged_points<T>(
    tracked histories: Cells<u8>,
    len: usize,
) -> (tracked out: (Map<usize, AtomicPointsTo<u8>>, Ghost<Map<usize, nat>>))
    requires forall |i: usize| #[trigger] histories.contains_key(i) <==> i < len,
    ensures
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < len,
        forall |i: usize| #[trigger] out.1@.contains_key(i) <==> i < len,
        forall |i: usize| i < len ==> #[trigger] out.0[i] == histories[i].0 && out.1@[i] == histories[i].1@.0,
    decreases len,
{
    if len == 0 {
        (Map::tracked_empty(), Ghost(Map::empty()))
    } else {
        let last = (len - 1) as usize;
        let tracked mut rest = histories;
        let tracked (pt, Ghost(clear)) = rest.tracked_remove(last);
        let tracked (mut points, Ghost(empties)) = extract_tagged_points::<T>(rest, last);
        points.tracked_insert(last, pt);
        (points, Ghost(empties.insert(last, clear.0)))
    }
}

/// Splits a vacant tagged chunk's per-slot entries into `Life::begin` inputs: view-sealed payload
/// cells, atomic tag words, and their latest EMPTY timestamps.
pub(in crate::queues::chunk) proof fn split_vacant_tagged<T>(
    slots: Seq<TaggedSlot<T>>,
    tracked vacancy: TaggedInitialization<T>,
    tracked seen: &mut ViewSeen,
) -> (tracked out: (
    Map<usize, ViewAt<PointsTo<T>>>,
    Map<usize, AtomicPointsTo<u8>>,
    Ghost<Map<usize, nat>>,
))
    requires
        vacant_tagged(slots, vacancy),
        slots.len() <= usize::MAX,
        old(seen)@.contains(vacancy.1@),
    ensures
        final(seen)@.contains(old(seen)@),
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() ==> {
            &&& tagged_vacancy(slots, i, #[trigger] out.0[i], final(seen)@)
            &&& out.1[i].loc() == slots[i as int].state.loc()
            &&& crate::queues::verus::front_history::front_history(out.1[i], out.2@[i], EMPTY, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(out.1[i], final(seen)@, out.2@[i])
            &&& final(seen)@.contains(out.1[i].hist().thread_view(out.2@[i]))
        },
{
    let tracked (map, vac_view) = vacancy;
    let ghost original = map;
    let ghost vac_v = vac_view@;
    let ghost start = seen@;
    let tracked (values, histories, joined) = split_tagged(map, slots.len() as usize, *seen);
    *seen = joined;
    let tracked (points, Ghost(empties)) = extract_tagged_points::<T>(histories, slots.len() as usize);
    ThreadView::contains_trans(seen@, start, vac_v);
    assert forall |i: usize| i < slots.len() implies {
        &&& tagged_vacancy(slots, i, #[trigger] values[i], seen@)
        &&& points[i].loc() == slots[i as int].state.loc()
        &&& crate::queues::verus::front_history::front_history(points[i], empties[i], EMPTY, None)
        &&& crate::queues::verus::growing_physical::life::seen_at(points[i], seen@, empties[i])
        &&& seen@.contains(points[i].hist().thread_view(empties[i]))
    } by {
        assert(tagged_entry_vacant(slots[i as int], original[i], vac_v));
        match_tagged_vacancy(slots, i, values[i], seen@);
        ThreadView::contains_trans(seen@, vac_v, original[i].2@.1);
        ThreadView::contains_trans(seen@, original[i].2@.1, points[i].hist().thread_view(empties[i]));
        points[i].get_timestamp_monotonic(seen@, original[i].2@.1);
    };
    (values, points, Ghost(empties))
}

impl<T> TaggedSlot<T> {
    pub(in crate::queues) closed spec fn bounded_word(&self) -> vstd::cell::CellId {
        self.state.loc()
    }

    pub(in crate::queues::chunk) proof fn bounded_word_is_tag(&self)
        ensures self.bounded_word() == self.state.loc(),
    {}
}

pub(in crate::queues) open spec fn tagged_payload_word() -> spec_fn(u8) -> bool {
    |word: u8| word == FULL
}

/// Installs the original tag histories and returns the front-parking authority paired with `BoundedFrontPark`.
pub(in crate::queues) proof fn install_physical_with_front<T, R: Objective>(
    slots: Seq<TaggedSlot<T>>, key: BoundedKey, namespace: int,
    records: spec_fn(usize, R, AtomicPointsTo<u8>, crate::queues::verus::front_history::FrontMessage<u8>) -> bool,
    same_item: spec_fn(R, R) -> bool,
    tracked init: TaggedInitialization<T>, tracked window: Window<R>, floor: HeadFloor, tracked producer_seen: ViewSeen,
    tracked allocation_seen: ViewSeen,
) -> (tracked out: (
    PhysicalInvariant<R, ViewAt<PointsTo<T>>, u8>,
    PhysicalReader,
    ViewSeen,
    PhysicalWriter,
    PublicationInstance,
    GhostVarAuth<Option<(ThreadView, (int, FrontClaim))>>,
))
    requires
        initialized_tagged(slots, init.0, init.1@),
        slots.len() == key.cells.len(), slots.len() <= usize::MAX,
        forall |i: usize| i < slots.len() ==> #[trigger] slots[i as int].bounded_word() == key.cells[i as int],
        window.valid(key), window.first() == 0, window.end() == 0,
        covers_head_message(window.head, floor), producer_seen@.contains(floor.seen),
        window.tickets.visible(producer_seen@),
        sees_latest(window.head.word(), producer_seen@, window.head.tip()),
        window.tickets.positions().epoch == floor.position + 2 * key.capacity,
        window.claim.is_none(), !window.parked_claim, window.taken.is_none(), window.republished.is_none(), window.reservation().is_none(),
        window.head_ticket() == 0, window.tail_ticket() == 0,
        window.released == 0, window.cleared == 0,
        window.rights == Map::empty(), window.retired == Map::empty(),
    ensures
        out.0.is_bounded(),
        out.0.constant().window == key, out.0.constant().vacancy == EMPTY,
        out.0.constant().payload == tagged_payload_word(),
        out.0.constant().claim_history == (|point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point))),
        out.0.constant().records == records,
        out.0.constant().same_item == same_item,
        out.0.constant().reader == out.1.id(), out.0.constant().initial == out.2@,
        out.0.namespace() == namespace,
        out.0.constant().writer == out.3.id(),
        out.0.constant().front_park == out.5.id(),
        out.0.constant().registry == Some(out.4.id()),
        out.3@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen@, floor, pending_refresh: None, initial: out.2@, park_token: None }),
        out.0.constant().vacant == (|i: usize, value: ViewAt<PointsTo<T>>, seen: ThreadView|
            tagged_vacancy(slots, i, value, seen)),
        out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.2@, taken: false, republished: false, front_parked: false }),
        out.2@.contains(init.1@),
        out.2@.contains(producer_seen@), out.2@.contains(allocation_seen@),
        out.5@.is_none(),
{
    let tracked (initial, slot_seen) = init;
    let tracked initialized = slot_seen.join(producer_seen).join(allocation_seen);
    window.head.word().get_timestamp_monotonic(initialized@, producer_seen@);
    let ghost original = initial;
    let ghost initial_seen = initialized@;
    let tracked (values, histories, initialized) = split_tagged(initial, slots.len() as usize, initialized);
    assert forall |i: usize| i < slots.len() implies {
        let (point, ready) = #[trigger] histories[i];
        &&& point.loc() == key.cells[i as int]
        &&& point.hist().is_singleton(ready@.0, (EMPTY, ready@.1))
        &&& point.get_timestamp(ready@.1) matches Some(seen) && ready@.0 <= seen
        &&& initialized@.contains(ready@.1)
    } by {
        assert(histories[i] == (original[i].1, original[i].2));
        assert(initial_seen.contains(histories[i].1@.1));
        assert(slots[i as int].bounded_word() == key.cells[i as int]);
    };
    assert forall |i: usize| i < slots.len() implies
        tagged_vacancy(slots, i, #[trigger] values[i], initialized@) by {
        assert(values[i].value() == original[i].0);
        assert(original.contains_key(i));
    };
    let tracked (prepared, reader, writer, registry, front_auth) = prepare_with_front(
        key, EMPTY, tagged_payload_word(),
        |point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point)), initialized@,
        records, |i, value, seen| tagged_vacancy(slots, i, value, seen), same_item,
        values, window, histories, floor, producer_seen@);
    (prepared.install(namespace), reader, initialized, writer, registry, front_auth)
}

/// Installs the original tag histories and returns the original vacant value cells separately.
pub(in crate::queues) proof fn install_physical<T, R: Objective>(
    slots: Seq<TaggedSlot<T>>, key: BoundedKey, namespace: int,
    records: spec_fn(usize, R, AtomicPointsTo<u8>, crate::queues::verus::front_history::FrontMessage<u8>) -> bool,
    same_item: spec_fn(R, R) -> bool,
    tracked init: TaggedInitialization<T>, tracked window: Window<R>, floor: HeadFloor, tracked producer_seen: ViewSeen,
    tracked allocation_seen: ViewSeen,
) -> (tracked out: (PhysicalInvariant<R, ViewAt<PointsTo<T>>, u8>, PhysicalReader, ViewSeen, PhysicalWriter, PublicationInstance))
    requires
        initialized_tagged(slots, init.0, init.1@),
        slots.len() == key.cells.len(), slots.len() <= usize::MAX,
        forall |i: usize| i < slots.len() ==> #[trigger] slots[i as int].bounded_word() == key.cells[i as int],
        window.valid(key), window.first() == 0, window.end() == 0,
        covers_head_message(window.head, floor), producer_seen@.contains(floor.seen),
        window.tickets.visible(producer_seen@),
        sees_latest(window.head.word(), producer_seen@, window.head.tip()),
        window.tickets.positions().epoch == floor.position + 2 * key.capacity,
        window.claim.is_none(), !window.parked_claim, window.taken.is_none(), window.republished.is_none(), window.reservation().is_none(),
        window.head_ticket() == 0, window.tail_ticket() == 0,
        window.released == 0, window.cleared == 0,
        window.rights == Map::empty(), window.retired == Map::empty(),
    ensures
        out.0.is_bounded(),
        out.0.constant().window == key, out.0.constant().vacancy == EMPTY,
        out.0.constant().payload == tagged_payload_word(),
        out.0.constant().claim_history == (|point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point))),
        out.0.constant().records == records,
        out.0.constant().same_item == same_item,
        out.0.constant().reader == out.1.id(), out.0.constant().initial == out.2@,
        out.0.namespace() == namespace,
        out.0.constant().writer == out.3.id(),
        out.0.constant().registry == Some(out.4.id()),
        out.3@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen@, floor, pending_refresh: None, initial: out.2@, park_token: None }),
        out.0.constant().vacant == (|i: usize, value: ViewAt<PointsTo<T>>, seen: ThreadView|
            tagged_vacancy(slots, i, value, seen)),
        out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.2@, taken: false, republished: false, front_parked: false }),
        out.2@.contains(init.1@),
        out.2@.contains(producer_seen@), out.2@.contains(allocation_seen@),
{
    let tracked (inv, reader, initialized, writer, registry, _front_auth) = install_physical_with_front(
        slots, key, namespace, records, same_item, init, window, floor, producer_seen, allocation_seen,
    );
    (inv, reader, initialized, writer, registry)
}

/// Separates atomic histories from uninitialized value permissions for a growing chunk life.
pub(in crate::queues::chunk) proof fn tagged_vacant_to_life_parts<T>(
    slots: Seq<TaggedSlot<T>>, tracked vacancy: TaggedInitialization<T>, tracked seen: ViewSeen,
) -> (tracked out: (Map<usize, ViewAt<PointsTo<T>>>, Map<usize, AtomicPointsTo<u8>>, Ghost<Map<usize, nat>>, ViewSeen))
    requires vacant_tagged(slots, vacancy), slots.len() <= usize::MAX,
    ensures
        out.3@.contains(vacancy.1@),
        out.3@.contains(seen@),
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] out.0.contains_key(i) ==> tagged_vacancy(slots, i, out.0[i], out.3@),
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() ==> {
            &&& (#[trigger] out.1[i]).loc() == slots[i as int].state.loc()
            &&& crate::queues::verus::front_history::front_history(out.1[i], out.2@[i], EMPTY, None)
            &&& crate::queues::verus::growing_physical::life::seen_at(out.1[i], out.3@, out.2@[i])
            &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
        },
{
    let tracked (raw, slot_seen) = vacancy;
    let tracked joined = slot_seen.join(seen);
    let ghost orig = raw;
    let ghost joined_view = joined@;
    let tracked (values, histories, ready) = split_tagged(raw, slots.len() as usize, joined);
    let tracked (points, Ghost(empties)) = split_tagged_points(histories, slots.len() as usize);
    assert forall |i: usize| i < slots.len() implies tagged_vacancy(slots, i, #[trigger] values[i], ready@) by {
        assert(values[i].value() == orig[i].0);
        assert(orig.contains_key(i));
    };
    assert forall |i: usize| i < slots.len() implies {
        &&& (#[trigger] points[i]).loc() == slots[i as int].state.loc()
        &&& crate::queues::verus::front_history::front_history(points[i], empties[i], EMPTY, None)
        &&& crate::queues::verus::growing_physical::life::seen_at(points[i], ready@, empties[i])
        &&& ready@.contains(points[i].hist().thread_view(empties[i]))
    } by {
        assert(orig.contains_key(i));
        assert(points[i] == orig[i].1);
        assert(empties[i] == orig[i].2@.0);
        ThreadView::contains_trans(ready@, joined_view, slot_seen@);
        ThreadView::contains_trans(ready@, slot_seen@, orig[i].2@.1);
        ThreadView::contains_trans(ready@, orig[i].2@.1, points[i].hist().thread_view(empties[i]));
        points[i].get_timestamp_monotonic(ready@, orig[i].2@.1);
    };
    (values, points, Ghost(empties), ready)
}

proof fn split_tagged_points(
    tracked histories: Cells<u8>, len: usize,
) -> (tracked out: (Map<usize, AtomicPointsTo<u8>>, Ghost<Map<usize, nat>>))
    requires forall |i: usize| #[trigger] histories.contains_key(i) <==> i < len,
    ensures
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < len,
        forall |i: usize| #[trigger] out.1@.contains_key(i) <==> i < len,
        forall |i: usize| i < len ==> #[trigger] out.0[i] == histories[i].0 && out.1@[i] == histories[i].1@.0,
    decreases len,
{
    if len == 0 {
        (Map::tracked_empty(), Ghost(Map::empty()))
    } else {
        let last = (len - 1) as usize;
        let tracked mut rest = histories;
        let tracked (pt, stamp) = rest.tracked_remove(last);
        assert forall |i: usize| #[trigger] rest.contains_key(i) <==> i < last by {
            assert(histories.contains_key(i) <==> i < len);
        };
        let tracked (mut pts, Ghost(emps)) = split_tagged_points(rest, last);
        pts.tracked_insert(last, pt);
        (pts, Ghost(emps.insert(last, stamp@.0)))
    }
}

} // verus!

#[verus_verify]
#[verus_spec(slots =>
    with -> initial: Tracked<(Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>, ViewSeen)>
    ensures
        slots@.len() == len,
        allocated_capacity(slots) >= len,
        initialized_tagged(slots@, initial@.0, initial@.1@),
)]
fn allocate_tagged<T>(len: usize) -> Vec<TaggedSlot<T>> {
    let mut slots = vec_with_capacity(len);
    let mut index = 0;
    proof_decl! {
        let tracked mut initial = Map::tracked_empty();
        let tracked mut visible = ViewSeen::new();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= len, slots@.len() == index, allocated_capacity(slots) >= len,
            initialized_tagged(slots@, initial, visible@),
        decreases len - index
    ))]
    while index < len {
        proof_decl! {
            let ghost prior_slots = slots@;
            let ghost prior_init = initial;
            let ghost prior_view = visible@;
            let tracked permission;
            let tracked tag;
            let tracked seen;
            let ghost stamp;
        }
        let slot = {
            proof_with! { => (Tracked(permission), Tracked(tag), Tracked(seen), Ghost(stamp)) }
            TaggedSlot::initialize_payload()
        };
        vec_push_reserved(&mut slots, slot);
        verus_exec_expr! { proof {
            let ghost ready = seen@;
            initial.tracked_insert(index, (permission, tag, Ghost((stamp, ready))));
            visible = visible.join(seen);
            assert forall|i: usize| i < slots@.len() implies {
                let (perm, word, receipt) = #[trigger] initial[i];
                let slot = slots@[i as int];
                &&& perm.id() == slot.value.id()
                &&& perm.is_uninit()
                &&& word.loc() == slot.state.loc()
                &&& word.hist().is_singleton(receipt@.0, (EMPTY, receipt@.1))
                &&& sees_latest(word, receipt@.1, receipt@.0)
                &&& visible@.contains(receipt@.1)
            } by {
                if i != index {
                    assert(prior_init[i] == initial[i]);
                    assert(prior_slots[i as int] == slots@[i as int]);
                    assert(prior_view.contains(initial[i].2@.1));
                }
            };
        }}
        index += 1;
    }
    proof_with! { |= Tracked((initial, visible)) }
    slots
}

#[verus_verify]
#[verus_spec(out =>
    ensures out.0@.len() == len, initialized_tagged(out.0@, out.1@.0, out.1@.1@),
)]
pub(in crate::queues) fn boxed_tagged<T>(
    len: usize,
) -> (Box<[TaggedSlot<T>]>, Tracked<TaggedInitialization<T>>) {
    proof_decl! { let tracked initial; }
    let slots = {
        proof_with! { => Tracked(initial) }
        allocate_tagged(len)
    };
    let boxed = box_tagged_slots(slots);
    (boxed, verus_exec_expr! { Tracked(initial) })
}
