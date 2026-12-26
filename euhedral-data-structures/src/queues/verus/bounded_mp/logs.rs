// verus: proven
//! Append-only objective logs and window-transition helpers for bounded multi-producer queues.

use crate::queues::verus::growing_physical::tickets::{
    Ticket, TicketInstance, TicketNext, empty_tickets,
};
use crate::queues::verus::ownership::{
    Occurrence, Slot, Window, window_advances_refl, window_advances_trans,
};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, store_insert_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type WindowEntry<T> = (Ticket, GhostVarAuth<Window<T>>);
pub(in crate::queues) type WindowLog<T> = (TicketNext, Map<int, WindowEntry<T>>);
pub(in crate::queues) type WindowSnap<T> = (Ticket, GhostVar<Window<T>>);

pub(in crate::queues) open spec fn window_snap_valid<T>(
    snap: WindowSnap<T>, log: TicketInstance,
) -> bool {
    &&& snap.0.instance_id() == log.id()
    &&& snap.0.element().1@ == snap.1.id()
}

pub(in crate::queues) open spec fn window_entry_valid<T>(
    entry: WindowEntry<T>, index: int, log: TicketInstance, current: Window<T>,
) -> bool {
    &&& entry.0.instance_id() == log.id()
    &&& entry.0.element() == (index, Ghost(entry.1.id()))
    &&& entry.1@.advances(current)
}

pub(in crate::queues) open spec fn window_log_valid<T>(
    entries: WindowLog<T>, log: TicketInstance, current: Window<T>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall|i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && window_entry_valid(entries.1[i], i, log, current)
}

pub(in crate::queues) proof fn window_log_empty<T>(current: Window<T>)
    -> (tracked out: (TicketInstance, WindowLog<T>))
    ensures
        out.0.first() == 0,
        window_log_valid(out.1, out.0, current),
{
    let tracked (instance, next) = empty_tickets(0);
    (instance, (next, Map::tracked_empty()))
}

pub(in crate::queues) proof fn window_log_snapshot<T>(
    tracked entries: &mut WindowLog<T>, tracked log: &TicketInstance, current: Window<T>,
) -> (tracked snap: WindowSnap<T>)
    requires window_log_valid(*old(entries), *log, current),
    ensures
        window_log_valid(*final(entries), *log, current),
        window_snap_valid(snap, *log),
        snap.1@ == current,
{
    let i = entries.0.value();
    let tracked (auth, var) = GhostVarAuth::new(current);
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    window_advances_refl(current);
    assert forall|j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && window_entry_valid(entries.1[j], j, *log, current)
    by {
        if j != i {
            assert(old(entries).1.contains_key(j));
        }
    };
    (ticket, var)
}

pub(in crate::queues) proof fn window_log_advance<T>(
    entries: WindowLog<T>, log: TicketInstance, before: Window<T>, after: Window<T>,
)
    requires window_log_valid(entries, log, before), before.advances(after),
    ensures window_log_valid(entries, log, after),
{
    assert forall|i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && window_entry_valid(entries.1[i], i, log, after)
    by {
        assert(entries.1.contains_key(i));
        window_advances_trans(entries.1[i].1@, before, after);
    };
}

pub(in crate::queues) proof fn window_log_relates<T>(
    tracked entries: &mut WindowLog<T>, tracked log: &TicketInstance,
    tracked snap: &WindowSnap<T>, current: Window<T>,
)
    requires window_log_valid(*old(entries), *log, current), window_snap_valid(*snap, *log),
    ensures
        window_log_valid(*final(entries), *log, current),
        snap.1@.advances(current),
{
    let index = snap.0.element().0;
    log.observe(snap.0.element(), &mut entries.0, &snap.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(snap.0.element(), stored.0.element(), &snap.0, &stored.0);
    stored.1.agree(&snap.1);
}

pub(in crate::queues) ghost struct CounterEntry {
    pub stamp: nat,
    pub ticket: i64,
    pub message: ThreadView,
    pub pos: int,
    pub source: Option<nat>,
}

type CounterStored = (Ticket, GhostVarAuth<CounterEntry>);
pub(in crate::queues) type CounterLog = (TicketNext, Map<int, CounterStored>);
pub(in crate::queues) type CounterSnap = (Ticket, GhostVar<CounterEntry>);

pub(in crate::queues) open spec fn counter_snap_valid(
    snap: CounterSnap, log: TicketInstance,
) -> bool {
    &&& snap.0.instance_id() == log.id()
    &&& snap.0.element().1@ == snap.1.id()
}

pub(in crate::queues) open spec fn counter_entry_matches(
    entry: CounterEntry, point: AtomicPointsTo<i64>,
    positions: Map<nat, int>, sources: Option<Map<nat, Option<nat>>>,
) -> bool {
    &&& point.hist().get(entry.stamp) == Some((entry.ticket, entry.message))
    &&& positions.contains_key(entry.stamp)
    &&& positions[entry.stamp] == entry.pos
    &&& sources matches Some(srcs) ==> srcs.contains_key(entry.stamp) && srcs[entry.stamp] == entry.source
}

pub(in crate::queues) open spec fn counter_stored_valid(
    stored: CounterStored, index: int, log: TicketInstance, point: AtomicPointsTo<i64>,
    positions: Map<nat, int>, sources: Option<Map<nat, Option<nat>>>,
) -> bool {
    &&& stored.0.instance_id() == log.id()
    &&& stored.0.element() == (index, Ghost(stored.1.id()))
    &&& counter_entry_matches(stored.1@, point, positions, sources)
}

pub(in crate::queues) open spec fn counter_log_valid(
    entries: CounterLog, log: TicketInstance, point: AtomicPointsTo<i64>,
    positions: Map<nat, int>, sources: Option<Map<nat, Option<nat>>>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall|i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i)
            && counter_stored_valid(entries.1[i], i, log, point, positions, sources)
}

pub(in crate::queues) proof fn counter_log_empty(
    point: AtomicPointsTo<i64>, positions: Map<nat, int>, sources: Option<Map<nat, Option<nat>>>,
) -> (tracked out: (TicketInstance, CounterLog))
    ensures
        out.0.first() == 0,
        counter_log_valid(out.1, out.0, point, positions, sources),
{
    let tracked (instance, next) = empty_tickets(0);
    (instance, (next, Map::tracked_empty()))
}

pub(in crate::queues) proof fn counter_log_record(
    tracked entries: &mut CounterLog, tracked log: &TicketInstance,
    point: AtomicPointsTo<i64>, positions: Map<nat, int>, sources: Option<Map<nat, Option<nat>>>,
    entry: CounterEntry,
) -> (tracked snap: CounterSnap)
    requires
        counter_log_valid(*old(entries), *log, point, positions, sources),
        counter_entry_matches(entry, point, positions, sources),
    ensures
        counter_log_valid(*final(entries), *log, point, positions, sources),
        counter_snap_valid(snap, *log),
        snap.1@ == entry,
{
    let i = entries.0.value();
    let tracked (auth, var) = GhostVarAuth::new(entry);
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall|j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j)
            && counter_stored_valid(entries.1[j], j, *log, point, positions, sources)
    by {
        if j != i {
            assert(old(entries).1.contains_key(j));
        }
    };
    (ticket, var)
}

pub(in crate::queues) proof fn counter_log_authenticate(
    tracked entries: &mut CounterLog, tracked log: &TicketInstance, tracked snap: &CounterSnap,
    point: AtomicPointsTo<i64>, positions: Map<nat, int>, sources: Option<Map<nat, Option<nat>>>,
)
    requires
        counter_log_valid(*old(entries), *log, point, positions, sources),
        counter_snap_valid(*snap, *log),
    ensures
        counter_log_valid(*final(entries), *log, point, positions, sources),
        counter_entry_matches(snap.1@, point, positions, sources),
{
    let index = snap.0.element().0;
    log.observe(snap.0.element(), &mut entries.0, &snap.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(snap.0.element(), stored.0.element(), &snap.0, &stored.0);
    stored.1.agree(&snap.1);
}

pub(in crate::queues) proof fn counter_log_preserve(
    entries: CounterLog, log: TicketInstance,
    before: AtomicPointsTo<i64>, before_pos: Map<nat, int>, before_src: Option<Map<nat, Option<nat>>>,
    after: AtomicPointsTo<i64>, after_pos: Map<nat, int>, after_src: Option<Map<nat, Option<nat>>>,
    write_stamp: nat, write_val: i64, write_msg: ThreadView, write_pos: int, write_src: Option<nat>,
)
    requires
        counter_log_valid(entries, log, before, before_pos, before_src),
        store_insert_history(before, after, write_val, write_stamp, write_msg),
        after_pos == before_pos.insert(write_stamp, write_pos),
        before_src.is_some() == after_src.is_some(),
        before_src matches Some(bs) ==> after_src == Some(bs.insert(write_stamp, write_src)),
    ensures
        counter_log_valid(entries, log, after, after_pos, after_src),
{
    assert forall|i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i)
            && counter_stored_valid(entries.1[i], i, log, after, after_pos, after_src)
    by {
        assert(entries.1.contains_key(i));
        let entry = entries.1[i].1@;
        assert(before.hist().contains_timestamp(entry.stamp));
        assert(entry.stamp != write_stamp);
        assert(after.hist().get(entry.stamp) == before.hist().get(entry.stamp));
        assert(after_pos.contains_key(entry.stamp));
        assert(after_pos[entry.stamp] == before_pos[entry.stamp]);
        if let Some(bs) = before_src {
            let as_ = after_src.unwrap();
            assert(as_.contains_key(entry.stamp));
            assert(as_[entry.stamp] == bs[entry.stamp]);
        }
        assert(counter_entry_matches(entry, after, after_pos, after_src));
    };
}

pub(in crate::queues) proof fn identities_only_facts<T>(w: Window<T>)
    ensures
        w.identities_only().slots.map_values(|s: Slot<()>| s.item.id)
            =~= w.slots.map_values(|s: Slot<T>| s.item.id),
        w.identities_only().valid() == w.valid(),
        w.identities_only().identities() =~= w.identities(),
{
}

pub(in crate::queues) proof fn window_reserve_facts<T>(before: Window<T>, occ: Occurrence<T>)
    requires
        before.valid(),
        before.slots.len() < before.capacity,
        !before.identities_only().identities().contains(occ.id),
    ensures ({
        let after = Window {
            slots: before.slots.push(Slot { item: occ, published: false }),
            ..before
        };
        &&& after.valid()
        &&& after.identities_only().valid()
        &&& after.identities_only().slots =~= before.identities_only().slots.push(Slot {
            item: Occurrence { id: occ.id, value: () },
            published: false,
        })
        &&& after.identities_only().identities()
            =~= before.identities_only().identities().insert(occ.id)
        &&& before.advances(after)
        &&& before.producers_advance(after)
    }),
{
    identities_only_facts(before);
    let after = Window {
        slots: before.slots.push(Slot { item: occ, published: false }),
        ..before
    };
    let before_ids = before.slots.map_values(|s: Slot<T>| s.item.id);
    let after_ids = after.slots.map_values(|s: Slot<T>| s.item.id);
    assert(after_ids =~= before_ids.push(occ.id));
    assert(!before_ids.contains(occ.id)) by {
        if before_ids.contains(occ.id) {
            assert(before_ids.to_set().contains(occ.id));
        }
    };
    assert(after_ids.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < after_ids.len() && 0 <= j < after_ids.len() && i != j
            implies after_ids[i] != after_ids[j]
        by {
            if i < before_ids.len() && j < before_ids.len() {
                assert(before_ids[i] != before_ids[j]);
            } else if i == before_ids.len() {
                assert(after_ids[i] == occ.id);
                assert(before_ids[j] == after_ids[j]);
                if before_ids[j] == occ.id {
                    assert(before_ids.contains(occ.id));
                }
            } else {
                assert(after_ids[j] == occ.id);
                assert(before_ids[i] == after_ids[i]);
                if before_ids[i] == occ.id {
                    assert(before_ids.contains(occ.id));
                }
            }
        };
    };
    identities_only_facts(after);
    assert(after_ids.to_set() =~= before_ids.to_set().insert(occ.id)) by {
        assert forall|x: Loc|
            #![trigger after_ids.to_set().contains(x)]
            #![trigger before_ids.to_set().insert(occ.id).contains(x)]
            after_ids.to_set().contains(x) <==> before_ids.to_set().insert(occ.id).contains(x) by {
            if after_ids.to_set().contains(x) {
                let idx = choose|idx: int| 0 <= idx < after_ids.len() && after_ids[idx] == x;
                if idx < before_ids.len() {
                    assert(before_ids[idx] == x);
                }
            }
            if before_ids.to_set().contains(x) {
                let idx = choose|idx: int| 0 <= idx < before_ids.len() && before_ids[idx] == x;
                assert(after_ids[idx] == x);
            }
            if x == occ.id {
                assert(after_ids[before_ids.len() as int] == occ.id);
            }
        };
    };
}

pub(in crate::queues) proof fn window_publish_facts<T>(before: Window<T>, offset: int)
    requires
        before.valid(),
        0 <= offset < before.slots.len(),
        !before.slots[offset].published,
    ensures ({
        let after = Window {
            slots: before.slots.update(offset, Slot {
                item: before.slots[offset].item,
                published: true,
            }),
            ..before
        };
        &&& after.valid()
        &&& after.identities_only().valid()
        &&& after.identities_only().slots =~= before.identities_only().slots.update(offset, Slot {
            item: before.identities_only().slots[offset].item,
            published: true,
        })
        &&& after.identities_only().identities() =~= before.identities_only().identities()
        &&& before.advances(after)
        &&& before.producers_advance(after)
    }),
{
    identities_only_facts(before);
    let after = Window {
        slots: before.slots.update(offset, Slot {
            item: before.slots[offset].item,
            published: true,
        }),
        ..before
    };
    assert(after.slots.map_values(|s: Slot<T>| s.item.id) =~= before.slots.map_values(|s: Slot<T>| s.item.id));
    identities_only_facts(after);
}

pub(in crate::queues) proof fn window_remove_facts<T>(before: Window<T>)
    requires
        before.valid(),
        !before.blocks_read(),
    ensures ({
        let after = Window {
            head: before.head + 1,
            slots: before.slots.drop_first(),
            ..before
        };
        let id = before.slots.first().item.id;
        &&& after.valid()
        &&& after.identities_only().valid()
        &&& !before.identities_only().blocks_read()
        &&& before.identities_only().slots.first().item.id == id
        &&& before.identities_only().identities().contains(id)
        &&& after.identities_only().slots =~= before.identities_only().slots.drop_first()
        &&& after.identities_only().identities()
            =~= before.identities_only().identities().remove(id)
        &&& before.advances(after)
    }),
{
    identities_only_facts(before);
    let after = Window {
        head: before.head + 1,
        slots: before.slots.drop_first(),
        ..before
    };
    let id = before.slots.first().item.id;
    let before_ids = before.slots.map_values(|s: Slot<T>| s.item.id);
    let after_ids = after.slots.map_values(|s: Slot<T>| s.item.id);
    assert(before_ids[0] == id);
    assert(after_ids =~= before_ids.drop_first());
    assert(after_ids.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < after_ids.len() && 0 <= j < after_ids.len() && i != j
            implies after_ids[i] != after_ids[j]
        by {
            assert(after_ids[i] == before_ids[i + 1]);
            assert(after_ids[j] == before_ids[j + 1]);
            assert(before_ids[i + 1] != before_ids[j + 1]);
        };
    };
    identities_only_facts(after);
    assert(after_ids.to_set() =~= before_ids.to_set().remove(id)) by {
        assert forall|x: Loc|
            #![trigger after_ids.to_set().contains(x)]
            #![trigger before_ids.to_set().remove(id).contains(x)]
            after_ids.to_set().contains(x) <==> before_ids.to_set().remove(id).contains(x) by {
            if after_ids.to_set().contains(x) {
                let idx = choose|idx: int| 0 <= idx < after_ids.len() && after_ids[idx] == x;
                assert(before_ids[idx + 1] == x);
                assert(before_ids[idx + 1] != before_ids[0]);
            }
            if before_ids.to_set().contains(x) && x != id {
                let idx = choose|idx: int| 0 <= idx < before_ids.len() && before_ids[idx] == x;
                assert(idx != 0);
                assert(after_ids[idx - 1] == x);
            }
        };
    };
}

} // verus!
