// verus: proven
//! Allocation and exact initial permissions for native compact slots.

use super::{CompactPointer, PointerSlot, boxed_storage::box_compact_slots};
use crate::collections::vec_support::{vec_push_reserved, vec_with_capacity};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::FrontClaim;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::LINK_ADDRESS;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadFloor;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::initialization::{
    InitializedWindow, prepare_with_front,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{ClaimedHistory, PhysicalReader, ReaderProgress};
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
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

impl<T: CompactPointer> PointerSlot<T> {
    pub(in crate::queues) closed spec fn bounded_word(&self) -> vstd::cell::CellId {
        self.ptr.loc()
    }

    pub(in crate::queues::chunk) proof fn bounded_word_is_tag(&self)
        ensures self.bounded_word() == self.ptr.loc(),
    {}
}

pub(in crate::queues) type CompactInitialization = (Map<usize, (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>)>, ViewSeen);

pub(in crate::queues) closed spec fn initialized_compact<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, init: Map<usize, (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>)>, view: ThreadView,
) -> bool {
    &&& forall|index: usize| #[trigger] init.contains_key(index) <==> index < slots.len()
    &&& forall|index: usize| index < slots.len() ==> {
        let (point, ready) = #[trigger] init[index];
        &&& point.loc() == slots[index as int].ptr.loc()
        &&& point.hist().is_singleton(ready@.0, (ptr::null_mut::<u8>(), ready@.1))
        &&& sees_latest(point, ready@.1, ready@.0)
        &&& view.contains(ready@.1)
    }
}


/// The right to one vacant slot: its latest null word.
pub(in crate::queues) type CompactVacantSlot = (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>);

pub(in crate::queues) closed spec fn compact_entry_vacant<T: CompactPointer>(
    slot: PointerSlot<T>, entry: (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>), view: ThreadView,
) -> bool {
    let (point, clear) = entry;
    &&& point.loc() == slot.ptr.loc()
    &&& point.hist().get_value(clear@.0) == Some(ptr::null_mut::<u8>())
    &&& sees_latest(point, clear@.1, clear@.0)
    &&& view.contains(clear@.1)
    &&& clear@.1.contains(point.hist().thread_view(clear@.0))
}

pub(in crate::queues::chunk) proof fn prove_compact_entry_vacant<T: CompactPointer>(
    slot: PointerSlot<T>,
    entry: (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>),
    view: ThreadView,
)
    requires
        entry.0.loc() == slot.ptr.loc(),
        entry.0.hist().get_value(entry.1@.0) == Some(ptr::null_mut::<u8>()),
        sees_latest(entry.0, entry.1@.1, entry.1@.0),
        view.contains(entry.1@.1),
        entry.1@.1.contains(entry.0.hist().thread_view(entry.1@.0)),
    ensures
        compact_entry_vacant(slot, entry, view),
{}

/// Every physical slot owns its latest null pointer word.
pub(in crate::queues) closed spec fn vacant_compact<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, vacancy: CompactInitialization,
) -> bool {
    &&& forall |i: usize| #[trigger] vacancy.0.contains_key(i) <==> i < slots.len()
    &&& forall |i: usize| i < slots.len() ==> compact_entry_vacant(slots[i as int], #[trigger] vacancy.0[i], vacancy.1@)
}

/// Every physical slot but the one at `index` is vacant; that slot is absent.
pub(in crate::queues) closed spec fn vacant_compact_but<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, rest: CompactInitialization, index: usize,
) -> bool {
    &&& forall |i: usize| #[trigger] rest.0.contains_key(i) <==> (i < slots.len() && i != index)
    &&& forall |i: usize| i < slots.len() && i != index ==>
        compact_entry_vacant(slots[i as int], #[trigger] rest.0[i], rest.1@)
}

/// The slot at `index` joins the vacant ones once its link word is cleared to its latest null.
pub(in crate::queues::chunk) proof fn complete_compact_vacancy<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, tracked rest: CompactInitialization, index: usize,
    tracked tag: AtomicPointsTo<*mut u8>, stamp: nat, tracked seen: ViewSeen,
) -> (tracked full: CompactInitialization)
    requires
        vacant_compact_but(slots, rest, index), index < slots.len(),
        tag.loc() == slots[index as int].ptr.loc(), tag.hist().get_value(stamp) == Some(ptr::null_mut::<u8>()),
        sees_latest(tag, seen@, stamp), seen@.contains(rest.1@),
        seen@.contains(tag.hist().thread_view(stamp)),
    ensures
        vacant_compact(slots, full), full.1@ == seen@,
{
    let tracked (mut map, view) = rest;
    let tracked joined = seen;
    let ghost old_view = view@;
    map.tracked_insert(index, (tag, Ghost((stamp, seen@))));
    assert forall |i: usize| i < slots.len() implies
        compact_entry_vacant(slots[i as int], #[trigger] map[i], joined@) by {
        if i != index {
            ThreadView::contains_trans(joined@, old_view, map[i].1@.1);
        }
    };
    assert forall |i: usize| #[trigger] map.contains_key(i) <==> i < slots.len() by {};
    (map, joined)
}

/// The vacant rights of every slot but `index`, with the view they are seen under, form the remainder.
pub(in crate::queues::chunk) proof fn assemble_compact_but<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, tracked vacant: Map<usize, CompactVacantSlot>, tracked seen: ViewSeen, index: usize,
) -> (tracked rest: CompactInitialization)
    requires
        forall |i: usize| #[trigger] vacant.contains_key(i) <==> (i < slots.len() && i != index),
        forall |i: usize| i < slots.len() && i != index ==> compact_entry_vacant(slots[i as int], #[trigger] vacant[i], seen@),
    ensures vacant_compact_but(slots, rest, index), rest.1@ == seen@,
{
    (vacant, seen)
}

/// The parts of one vacant slot: its link word and the stamp of the latest empty write.
pub(in crate::queues::chunk) proof fn compact_slot_parts<T: CompactPointer>(
    slot: PointerSlot<T>, tracked entry: CompactVacantSlot, seen: ThreadView,
) -> (tracked parts: (AtomicPointsTo<*mut u8>, Ghost<nat>))
    requires compact_entry_vacant(slot, entry, seen),
    ensures
        parts.0.loc() == slot.ptr.loc(), parts.0.hist().get_value(parts.1@) == Some(ptr::null_mut::<u8>()),
        parts.0.hist().is_max_timestamp(parts.1@), parts.0.get_timestamp(seen).is_some(),
        parts.1@ <= parts.0.get_timestamp(seen).unwrap(),
        seen.contains(parts.0.hist().thread_view(parts.1@)),
{
    let tracked (point, clear) = entry;
    ThreadView::contains_trans(seen, clear@.1, point.hist().thread_view(clear@.0));
    point.get_timestamp_monotonic(seen, clear@.1);
    (point, Ghost(clear@.0))
}

/// The vacant right of the slot at `index` leaves a vacant chunk.
pub(in crate::queues::chunk) proof fn take_compact_slot<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, tracked full: CompactInitialization, index: usize,
) -> (tracked taken: (CompactInitialization, CompactVacantSlot))
    requires vacant_compact(slots, full), index < slots.len(),
    ensures
        vacant_compact_but(slots, taken.0, index), taken.0.1@ == full.1@,
        compact_entry_vacant(slots[index as int], taken.1, full.1@),
{
    let tracked (mut map, view) = full;
    let tracked slot = map.tracked_remove(index);
    assert forall |i: usize| #[trigger] map.contains_key(i) <==> (i < slots.len() && i != index) by {};
    ((map, view), slot)
}

pub(in crate::queues::chunk) proof fn initial_compact_vacancies<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, initial: CompactInitialization,
)
    requires initialized_compact(slots, initial.0, initial.1@),
    ensures vacant_compact(slots, initial),
{
    assert forall |i: usize| i < slots.len() implies {
        let (point, ready) = #[trigger] initial.0[i];
        point.hist().get_value(ready@.0) == Some(ptr::null_mut::<u8>())
    } by {
        let (point, ready) = initial.0[i];
        assert(point.hist().is_singleton(ready@.0, (ptr::null_mut::<u8>(), ready@.1)));
    };
}

pub(in crate::queues::chunk) proof fn project_compact_vacancy<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, vacancy: CompactInitialization, index: usize,
)
    requires vacant_compact(slots, vacancy), index < slots.len(),
    ensures
        vacancy.0.contains_key(index),
        vacancy.0[index].0.loc() == slots[index as int].bounded_word(),
        vacancy.0[index].0.hist().get_value(vacancy.0[index].1@.0) == Some(ptr::null_mut::<u8>()),
        sees_latest(vacancy.0[index].0, vacancy.1@, vacancy.0[index].1@.0),
{
    vacancy.0[index].0.get_timestamp_monotonic(vacancy.1@, vacancy.0[index].1@.1);
}

pub(in crate::queues::chunk) proof fn initialized_cell_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, init: CompactInitialization, index: usize,
)
    requires initialized_compact(slots, init.0, init.1@), index < slots.len(),
    ensures
        init.0.contains_key(index),
        init.0[index].0.loc() == slots[index as int].bounded_word(),
        init.0[index].0.hist().is_singleton(init.0[index].1@.0,
            (ptr::null_mut::<u8>(), init.0[index].1@.1)),
        sees_latest(init.0[index].0, init.0[index].1@.1, init.0[index].1@.0),
        init.1@.contains(init.0[index].1@.1),
{}

pub(in crate::queues) open spec fn compact_payload_word() -> spec_fn(*mut u8) -> bool {
    |word: *mut u8| word.addr() != 0 && word.addr() != LINK_ADDRESS
}

proof fn compact_vacancies(len: usize) -> (tracked rights: Map<usize, ()>)
    ensures forall |i: usize| #[trigger] rights.contains_key(i) <==> i < len,
    decreases len,
{
    if len == 0 {
        Map::tracked_empty()
    } else {
        let last = (len - 1) as usize;
        let tracked mut prefix = compact_vacancies(last);
        prefix.tracked_insert(last, ());
        prefix
    }
}

/// Packages the actual pointer-word permissions and front-parking authority returned by compact allocation.
pub(in crate::queues) proof fn prepare_physical_with_front<T: CompactPointer, R: Objective>(
    slots: Seq<PointerSlot<T>>, key: BoundedKey,
    records: spec_fn(usize, R, AtomicPointsTo<*mut u8>, crate::queues::verus::front_history::FrontMessage<*mut u8>) -> bool,
    same_item: spec_fn(R, R) -> bool,
    tracked init: CompactInitialization, tracked window: Window<R>, floor: HeadFloor, tracked producer_seen: ViewSeen,
    tracked allocation_seen: ViewSeen,
) -> (tracked out: (
    InitializedWindow<R, (), *mut u8>,
    PhysicalReader,
    ViewSeen,
    PhysicalWriter,
    PublicationInstance,
    GhostVarAuth<Option<(ThreadView, (int, FrontClaim))>>,
))
    requires
        initialized_compact(slots, init.0, init.1@),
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
        out.0.ready(),
        out.0.key().window == key,
        out.0.key().vacancy == ptr::null_mut::<u8>(),
        out.0.key().payload == compact_payload_word(),
        out.0.key().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
        out.0.key().records == records,
        out.0.key().vacant == (|_index: usize, _vacant: (), _seen: ThreadView| true),
        out.0.key().same_item == same_item,
        out.0.key().reader == out.1.id(), out.0.key().initial == out.2@,
        out.0.key().writer == out.3.id(),
        out.0.key().front_park == out.5.id(),
        out.0.key().registry == Some(out.4.id()),
        out.3@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen@, floor, pending_refresh: None, initial: out.2@, park_token: None }),
        out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.2@, taken: false, republished: false, front_parked: false }),
        out.2@.contains(init.1@),
        out.2@.contains(producer_seen@), out.2@.contains(allocation_seen@),
        out.5@.is_none(),
{
    let tracked (cells, slot_seen) = init;
    let tracked initialized = slot_seen.join(producer_seen).join(allocation_seen);
    window.head.word().get_timestamp_monotonic(initialized@, producer_seen@);
    assert forall |i: usize| i < slots.len() implies {
        let (point, ready) = #[trigger] cells[i];
        &&& point.loc() == key.cells[i as int]
        &&& point.hist().is_singleton(ready@.0, (ptr::null_mut::<u8>(), ready@.1))
        &&& point.get_timestamp(ready@.1) matches Some(seen) && ready@.0 <= seen
        &&& initialized@.contains(ready@.1)
    } by {
        assert(slots[i as int].bounded_word() == key.cells[i as int]);
    };
    let tracked vacancies = compact_vacancies(slots.len() as usize);
    let tracked (prepared, reader, writer, registry, front_auth) =
        prepare_with_front(key, ptr::null_mut::<u8>(), compact_payload_word(), |point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point)), initialized@, records, |_, _, _| true, same_item, vacancies, window, cells, floor, producer_seen@);
    (prepared, reader, initialized, writer, registry, front_auth)
}

/// Packages the actual pointer-word permissions returned by compact allocation.
pub(in crate::queues) proof fn prepare_physical<T: CompactPointer, R: Objective>(
    slots: Seq<PointerSlot<T>>, key: BoundedKey,
    records: spec_fn(usize, R, AtomicPointsTo<*mut u8>, crate::queues::verus::front_history::FrontMessage<*mut u8>) -> bool,
    same_item: spec_fn(R, R) -> bool,
    tracked init: CompactInitialization, tracked window: Window<R>, floor: HeadFloor, tracked producer_seen: ViewSeen,
    tracked allocation_seen: ViewSeen,
) -> (tracked out: (InitializedWindow<R, (), *mut u8>, PhysicalReader, ViewSeen, PhysicalWriter, PublicationInstance))
    requires
        initialized_compact(slots, init.0, init.1@),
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
        out.0.ready(),
        out.0.key().window == key,
        out.0.key().vacancy == ptr::null_mut::<u8>(),
        out.0.key().payload == compact_payload_word(),
        out.0.key().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
        out.0.key().records == records,
        out.0.key().vacant == (|_index: usize, _vacant: (), _seen: ThreadView| true),
        out.0.key().same_item == same_item,
        out.0.key().reader == out.1.id(), out.0.key().initial == out.2@,
        out.0.key().writer == out.3.id(),
        out.0.key().registry == Some(out.4.id()),
        out.3@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen@, floor, pending_refresh: None, initial: out.2@, park_token: None }),
        out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.2@, taken: false, republished: false, front_parked: false }),
        out.2@.contains(init.1@),
        out.2@.contains(producer_seen@), out.2@.contains(allocation_seen@),
{
    let tracked (prepared, reader, initialized, writer, registry, _front_auth) = prepare_physical_with_front(
        slots, key, records, same_item, init, window, floor, producer_seen, allocation_seen,
    );
    (prepared, reader, initialized, writer, registry)
}

/// Packages compact slot histories for a growing chunk life.
pub(in crate::queues::chunk) proof fn compact_vacant_to_life_parts<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, tracked vacancy: CompactInitialization, tracked seen: ViewSeen,
) -> (tracked out: (Map<usize, ()>, Map<usize, AtomicPointsTo<*mut u8>>, Ghost<Map<usize, nat>>, ViewSeen))
    requires vacant_compact(slots, vacancy), slots.len() <= usize::MAX,
    ensures
        out.3@.contains(vacancy.1@),
        out.3@.contains(seen@),
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() ==> {
            &&& (#[trigger] out.1[i]).loc() == slots[i as int].ptr.loc()
            &&& crate::queues::verus::front_history::front_history(out.1[i], out.2@[i], ptr::null_mut::<u8>(), None)
            &&& crate::queues::verus::growing_physical::life::seen_at(out.1[i], out.3@, out.2@[i])
            &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
        },
{
    let tracked (cells, slot_seen) = vacancy;
    let tracked ready = slot_seen.join(seen);
    let ghost orig = cells;
    let tracked vacancies = compact_vacancies(slots.len() as usize);
    let tracked (points, Ghost(empties)) = split_compact_points(cells, slots.len() as usize);
    assert forall |i: usize| i < slots.len() implies {
        &&& (#[trigger] points[i]).loc() == slots[i as int].ptr.loc()
        &&& crate::queues::verus::front_history::front_history(points[i], empties[i], ptr::null_mut::<u8>(), None)
        &&& crate::queues::verus::growing_physical::life::seen_at(points[i], ready@, empties[i])
        &&& ready@.contains(points[i].hist().thread_view(empties[i]))
    } by {
        assert(orig.contains_key(i));
        assert(points[i] == orig[i].0);
        assert(empties[i] == orig[i].1@.0);
        ThreadView::contains_trans(ready@, slot_seen@, orig[i].1@.1);
        ThreadView::contains_trans(ready@, orig[i].1@.1, points[i].hist().thread_view(empties[i]));
        points[i].get_timestamp_monotonic(ready@, orig[i].1@.1);
    };
    (vacancies, points, Ghost(empties), ready)
}

proof fn split_compact_points(
    tracked cells: Map<usize, (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>)>, len: usize,
) -> (tracked out: (Map<usize, AtomicPointsTo<*mut u8>>, Ghost<Map<usize, nat>>))
    requires forall |i: usize| #[trigger] cells.contains_key(i) <==> i < len,
    ensures
        forall |i: usize| #[trigger] out.0.contains_key(i) <==> i < len,
        forall |i: usize| #[trigger] out.1@.contains_key(i) <==> i < len,
        forall |i: usize| i < len ==> #[trigger] out.0[i] == cells[i].0 && out.1@[i] == cells[i].1@.0,
    decreases len,
{
    if len == 0 {
        (Map::tracked_empty(), Ghost(Map::empty()))
    } else {
        let last = (len - 1) as usize;
        let tracked mut rest = cells;
        let tracked (pt, stamp) = rest.tracked_remove(last);
        assert forall |i: usize| #[trigger] rest.contains_key(i) <==> i < last by {
            assert(cells.contains_key(i) <==> i < len);
        };
        let tracked (mut pts, Ghost(emps)) = split_compact_points(rest, last);
        pts.tracked_insert(last, pt);
        (pts, Ghost(emps.insert(last, stamp@.0)))
    }
}

} // verus!

#[verus_verify]
#[verus_spec(slots =>
    with -> initial: Tracked<(Map<usize, (AtomicPointsTo<*mut u8>, Ghost<(nat, ThreadView)>)>, ViewSeen)>
    ensures
        slots@.len() == len,
        allocated_capacity(slots) >= len,
        initialized_compact(slots@, initial@.0, initial@.1@),
)]
fn allocate_compact<T: CompactPointer>(len: usize) -> Vec<PointerSlot<T>> {
    let mut slots = vec_with_capacity(len);
    let mut index = 0;
    proof_decl! {
        let tracked mut initial = Map::tracked_empty();
        let tracked mut visible = ViewSeen::new();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= len, slots@.len() == index, allocated_capacity(slots) >= len,
            initialized_compact(slots@, initial, visible@),
        decreases len - index
    ))]
    while index < len {
        proof_decl! {
            let ghost prior_slots = slots@;
            let ghost prior_init = initial;
            let ghost prior_view = visible@;
            let tracked point;
            let tracked seen;
            let ghost stamp;
        }
        let slot = {
            proof_with! { => (Tracked(point), Tracked(seen), Ghost(stamp)) }
            PointerSlot::initialize_payload()
        };
        vec_push_reserved(&mut slots, slot);
        verus_exec_expr! { proof {
            let ghost ready = seen@;
            initial.tracked_insert(index, (point, Ghost((stamp, ready))));
            visible = visible.join(seen);
            assert forall|i: usize| i < slots@.len() implies {
                let (point, receipt) = #[trigger] initial[i];
                &&& point.loc() == slots@[i as int].ptr.loc()
                &&& point.hist().is_singleton(receipt@.0, (ptr::null_mut::<u8>(), receipt@.1))
                &&& sees_latest(point, receipt@.1, receipt@.0)
                &&& visible@.contains(receipt@.1)
            } by {
                if i != index {
                    assert(prior_init[i] == initial[i]);
                    assert(prior_slots[i as int] == slots@[i as int]);
                    assert(prior_view.contains(initial[i].1@.1));
                }
            };
        } }
        index += 1;
    }
    proof_with! { |= Tracked((initial, visible)) }
    slots
}

#[verus_verify]
#[verus_spec(out =>
    ensures out.0@.len() == len, initialized_compact(out.0@, out.1@.0, out.1@.1@),
)]
pub(super) fn boxed_compact<T: CompactPointer>(
    len: usize,
) -> (Box<[PointerSlot<T>]>, Tracked<CompactInitialization>) {
    proof_decl! { let tracked initial; }
    let slots = {
        proof_with! { => Tracked(initial) }
        allocate_compact(len)
    };
    let boxed = box_compact_slots(slots);
    (boxed, verus_exec_expr! { Tracked(initial) })
}
