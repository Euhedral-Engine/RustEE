// verus: proven
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;

use super::u32_slot_map_support::mixed_key;
use crate::collections::u32_slot_map::{Slot, U32SlotMapIter};
use vstd::std_specs::iter::ExactSizeIteratorSpecImpl;
use vstd::std_specs::iter::IteratorSpecImpl;

verus! {

broadcast use range_set_properties;

pub(in crate::collections) open spec fn power_of_two(capacity: usize) -> bool {
    capacity > 0 && capacity & (sub(capacity, 1)) == 0
}

pub(in crate::collections) proof fn doubled_capacity(capacity: usize)
    requires
        power_of_two(capacity),
        capacity <= usize::MAX / 2,
    ensures power_of_two((2 * capacity) as usize),
{
    assert(capacity & sub(capacity, 1) == 0 ==> (capacity << 1) & sub(capacity << 1, 1) == 0)
        by (bit_vector);
    assert(capacity << 1 == add(capacity, capacity)) by (bit_vector);
}

pub(in crate::collections) open spec fn distance(capacity: int, from: int, to: int) -> int {
    if from <= to { to - from } else { capacity - from + to }
}

pub(in crate::collections) open spec fn advance(capacity: int, from: int, by: int) -> int {
    if from + by < capacity { from + by } else { from + by - capacity }
}

pub(in crate::collections) open spec fn bucket(key: u32, capacity: nat) -> int {
    (mixed_key(key) as usize & sub(capacity as usize, 1)) as int
}

pub(in crate::collections) proof fn bucket_in_range(key: u32, capacity: usize)
    requires capacity > 0,
    ensures 0 <= bucket(key, capacity as nat) < capacity,
{
    let hash = mixed_key(key) as usize;
    assert(hash & sub(capacity, 1) < capacity) by (bit_vector)
        requires capacity > 0;
}

pub(in crate::collections) proof fn step(capacity: usize, index: usize)
    requires power_of_two(capacity), index < capacity,
    ensures
        (add(index, 1) & sub(capacity, 1)) as int == advance(capacity as int, index as int, 1),
        0 <= advance(capacity as int, index as int, 1) < capacity,
{
    assert(
        capacity > 0 && index < capacity && capacity & sub(capacity, 1) == 0
        ==> add(index, 1) & sub(capacity, 1) == if add(index, 1) == capacity { 0 } else { add(index, 1) }
    ) by (bit_vector);
}

pub(in crate::collections) proof fn masked_distance(capacity: usize, from: usize, to: usize, delta: usize)
    requires
        power_of_two(capacity),
        from < capacity,
        to < capacity,
        delta as int == if from <= to { to - from } else { usize::MAX + 1 - from + to },
    ensures
        (delta & sub(capacity, 1)) as int == distance(capacity as int, from as int, to as int),
{
    let max = usize::MAX;
    assert(max <= !0usize) by (bit_vector);
    assert(max == !0usize);
    assert(delta == if from <= to {
        sub(to, from)
    } else {
        add(sub(max, from), add(to, 1))
    });
    assert(
        capacity > 0 && from < capacity && to < capacity && capacity & sub(capacity, 1) == 0
        ==> (if from <= to { sub(to, from) } else { add(sub(!0usize, from), add(to, 1)) })
            & sub(capacity, 1)
            == if from <= to { sub(to, from) } else { add(sub(capacity, from), to) }
    ) by (bit_vector);
}

pub(in crate::collections) open spec fn live(slots: Seq<Slot>, index: int, hole: int) -> bool {
    0 <= index < slots.len() && index != hole && slots[index].occupied
}

pub(in crate::collections) open spec fn occupied_indices(slots: Seq<Slot>, start: int) -> Set<int> {
    Set::<int>::range(start, slots.len() as int).filter(|index: int| slots[index].occupied)
}

pub(in crate::collections) open spec fn pairs(slots: Seq<Slot>, hole: int) -> ISet<(u32, usize)> {
    ISet::new(|pair: (u32, usize)| exists|index: int| #[trigger] live(slots, index, hole)
        && slots[index].key == pair.0 && slots[index].value == pair.1)
}

pub(in crate::collections) open spec fn unique(slots: Seq<Slot>, hole: int) -> bool {
    forall|left: int, right: int| #[trigger] live(slots, left, hole) && #[trigger] live(slots, right, hole)
        && slots[left].key == slots[right].key ==> left == right
}

pub(in crate::collections) open spec fn path_contains(capacity: int, home: int, end: int, at: int) -> bool {
    distance(capacity, home, at) < distance(capacity, home, end)
}

pub(in crate::collections) open spec fn reaches(slots: Seq<Slot>, hole: int) -> bool {
    forall|index: int, at: int|
        #[trigger] live(slots, index, hole)
        && 0 <= at < slots.len()
        && #[trigger] path_contains(slots.len() as int, bucket(slots[index].key, slots.len()), index, at)
        ==> slots[at].occupied
}

pub(in crate::collections) open spec fn valid(slots: Seq<Slot>, len: usize) -> bool {
    &&& occupied_indices(slots, 0).len() == len
    &&& unique(slots, -1)
    &&& reaches(slots, -1)
}

pub(in crate::collections) open spec fn absent(slots: Seq<Slot>, key: u32) -> bool {
    forall|index: int| #[trigger] live(slots, index, -1) ==> slots[index].key != key
}

pub(in crate::collections) proof fn vacancy(slots: Seq<Slot>, len: usize) -> (index: int)
    requires valid(slots, len), len < slots.len(),
    ensures 0 <= index < slots.len(), !slots[index].occupied,
{
    let range = Set::<int>::range(0, slots.len() as int);
    range_set_properties(0int, slots.len() as int);
    if forall|i: int| 0 <= i < slots.len() ==> #[trigger] slots[i].occupied {
        assert(occupied_indices(slots, 0) =~= range);
        assert(false);
    }
    choose|i: int| 0 <= i < slots.len() && !#[trigger] slots[i].occupied
}

pub(in crate::collections) proof fn empty_table(slots: Seq<Slot>)
    requires forall|i: int| 0 <= i < slots.len() ==> !#[trigger] slots[i].occupied,
    ensures valid(slots, 0), pairs(slots, -1) =~= ISet::empty(),
{
    assert(occupied_indices(slots, 0) =~= Set::empty());
    assert forall|pair: (u32, usize)| #[trigger] pairs(slots, -1).contains(pair) implies false by {
        let i = choose|i: int| #[trigger] live(slots, i, -1)
            && slots[i].key == pair.0 && slots[i].value == pair.1;
        assert(!slots[i].occupied);
    }
}

pub(in crate::collections) proof fn probe_result(slots: Seq<Slot>, key: u32, index: int)
    requires
        0 <= index < slots.len(),
        if slots[index].occupied { slots[index].key == key } else { absent(slots, key) },
    ensures
        if slots[index].occupied {
            pairs(slots, -1).contains((key, slots[index].value))
        } else {
            forall|value: usize| !#[trigger] pairs(slots, -1).contains((key, value))
        },
{
    if slots[index].occupied {
        assert(live(slots, index, -1));
    } else {
        assert forall|value: usize| #[trigger] pairs(slots, -1).contains((key, value)) implies false by {
            let i = choose|i: int| #[trigger] live(slots, i, -1)
                && slots[i].key == key && slots[i].value == value;
            assert(slots[i].key != key);
        }
    }
}

pub(in crate::collections) proof fn exact_lookup(slots: Seq<Slot>, key: u32, index: int)
    requires
        0 <= index < slots.len(),
        unique(slots, -1),
        if slots[index].occupied { slots[index].key == key } else { absent(slots, key) },
    ensures
        forall|candidate: usize| #[trigger] pairs(slots, -1).contains((key, candidate))
            == (slots[index].occupied && slots[index].value == candidate),
{
    probe_result(slots, key, index);
    if slots[index].occupied {
        assert(live(slots, index, -1));
        assert forall|value: usize| #[trigger] pairs(slots, -1).contains((key, value))
            implies value == slots[index].value by {
            let i = choose|i: int| #[trigger] live(slots, i, -1)
                && slots[i].key == key && slots[i].value == value;
            assert(i == index);
        }
    }
}

pub(in crate::collections) proof fn absent_after_probe(slots: Seq<Slot>, key: u32, index: int)
    requires
        0 <= index < slots.len() <= usize::MAX,
        !slots[index].occupied,
        reaches(slots, -1),
        forall|at: int| 0 <= at < slots.len()
            && #[trigger] distance(slots.len() as int, bucket(key, slots.len()), at)
                < distance(slots.len() as int, bucket(key, slots.len()), index)
            ==> slots[at].occupied && slots[at].key != key,
    ensures absent(slots, key),
{
    bucket_in_range(key, slots.len() as usize);
    assert forall|found: int| #[trigger] live(slots, found, -1) implies slots[found].key != key by {
        if slots[found].key == key {
            let home = bucket(key, slots.len());
            let length = slots.len() as int;
            if distance(length, home, found) < distance(length, home, index) {
                assert(slots[found].key != key);
            } else {
                assert(found != index);
                assert(path_contains(length, home, found, index));
                assert(slots[index].occupied);
            }
        }
    }
}

pub(in crate::collections) proof fn no_live_entries(slots: Seq<Slot>)
    requires valid(slots, 0),
    ensures pairs(slots, -1) =~= ISet::empty(),
{
    assert forall|i: int| 0 <= i < slots.len() implies !#[trigger] slots[i].occupied by {
        if slots[i].occupied {
            assert(occupied_indices(slots, 0).contains(i));
        }
    }
    empty_table(slots);
}

pub(in crate::collections) proof fn inserted(
    prior: Seq<Slot>, after: Seq<Slot>, index: int, slot: Slot,
)
    requires
        0 <= index < prior.len(),
        after == prior.update(index, slot),
        slot.occupied,
        unique(prior, -1),
        reaches(prior, -1),
            if prior[index].occupied {
            prior[index].key == slot.key
        } else {
            absent(prior, slot.key)
            && forall|at: int| 0 <= at < prior.len()
                && #[trigger] path_contains(prior.len() as int, bucket(slot.key, prior.len()), index, at)
                ==> prior[at].occupied
        },
    ensures
        unique(after, -1),
        reaches(after, -1),
        occupied_indices(after, 0).len() == occupied_indices(prior, 0).len()
            + if prior[index].occupied { 0int } else { 1int },
        pairs(after, -1) =~= if prior[index].occupied {
            pairs(prior, -1).remove((slot.key, prior[index].value)).insert((slot.key, slot.value))
        } else {
            pairs(prior, -1).insert((slot.key, slot.value))
        },
{
    assert(occupied_indices(after, 0) =~= occupied_indices(prior, 0).insert(index));
    assert forall|left: int, right: int| #[trigger] live(after, left, -1) && #[trigger] live(after, right, -1)
        && after[left].key == after[right].key implies left == right by {
        if left == index && right != index {
            assert(live(prior, right, -1));
            if prior[index].occupied {
                assert(live(prior, index, -1));
            }
        } else if left != index && right == index {
            assert(live(prior, left, -1));
            if prior[index].occupied {
                assert(live(prior, index, -1));
            }
        } else if left != index && right != index {
            assert(live(prior, left, -1) && live(prior, right, -1));
        }
    }
    assert forall|i: int, at: int| #[trigger] live(after, i, -1) && 0 <= at < after.len()
        && #[trigger] path_contains(after.len() as int, bucket(after[i].key, after.len()), i, at)
        implies after[at].occupied by {
        if i != index || prior[index].occupied {
            assert(live(prior, i, -1));
            assert(path_contains(prior.len() as int, bucket(prior[i].key, prior.len()), i, at));
        }
    }
    let new_pair = (slot.key, slot.value);
    let old_pair = (slot.key, prior[index].value);
    let result = if prior[index].occupied {
        pairs(prior, -1).remove(old_pair).insert(new_pair)
    } else {
        pairs(prior, -1).insert(new_pair)
    };
    assert forall|pair: (u32, usize)| #[trigger] pairs(after, -1).contains(pair)
        implies result.contains(pair) by {
        let i = choose|i: int| #[trigger] live(after, i, -1)
            && after[i].key == pair.0 && after[i].value == pair.1;
        if i == index {
            assert(pair == new_pair);
        } else {
            assert(live(prior, i, -1));
            if prior[index].occupied && pair == old_pair {
                assert(live(prior, index, -1));
                assert(false);
            }
        }
    }
    assert forall|pair: (u32, usize)| #[trigger] result.contains(pair)
        implies pairs(after, -1).contains(pair) by {
        if pair == new_pair {
            assert(live(after, index, -1));
        } else {
            let i = choose|i: int| #[trigger] live(prior, i, -1)
                && prior[i].key == pair.0 && prior[i].value == pair.1;
            assert(i != index);
            assert(live(after, i, -1));
        }
    }
}

pub(in crate::collections) open spec fn scan_order(capacity: int, anchor: int, index: int) -> int {
    if anchor == index { capacity } else { distance(capacity, anchor, index) }
}

pub(in crate::collections) proof fn in_linear_order(
    capacity: int, anchor: int, home: int, index: int, at: int,
)
    requires
        0 <= anchor < capacity,
        0 <= home < capacity,
        0 <= index < capacity,
        0 <= at < capacity,
        index != anchor,
        !path_contains(capacity, home, index, anchor),
    ensures
        0 < distance(capacity, anchor, home) <= distance(capacity, anchor, index),
        path_contains(capacity, home, index, at) == (
            distance(capacity, anchor, home) <= scan_order(capacity, anchor, at)
                < distance(capacity, anchor, index)
        ),
{}

pub(in crate::collections) proof fn path_order(
    slots: Seq<Slot>, hole: int, anchor: int, index: int, at: int,
)
    requires
        reaches(slots, hole),
        0 <= anchor < slots.len() <= usize::MAX,
        !slots[anchor].occupied,
        live(slots, index, hole),
        0 <= at < slots.len(),
    ensures
        path_contains(slots.len() as int, bucket(slots[index].key, slots.len()), index, at) ==
            (distance(slots.len() as int, anchor, bucket(slots[index].key, slots.len()))
                <= scan_order(slots.len() as int, anchor, at)
                < distance(slots.len() as int, anchor, index)),
{
    let capacity = slots.len() as int;
    let home = bucket(slots[index].key, slots.len());
    bucket_in_range(slots[index].key, slots.len() as usize);
    assert(!path_contains(capacity, home, index, anchor));
    in_linear_order(capacity, anchor, home, index, at);
}

pub(in crate::collections) proof fn omit(slots: Seq<Slot>, hole: int)
    requires live(slots, hole, -1), unique(slots, -1), reaches(slots, -1),
    ensures
        pairs(slots, hole) =~= pairs(slots, -1).remove((slots[hole].key, slots[hole].value)),
        unique(slots, hole),
        reaches(slots, hole),
{
    let removed = (slots[hole].key, slots[hole].value);
    let after = pairs(slots, hole);
    assert forall|pair: (u32, usize)| #[trigger] after.contains(pair)
        implies pairs(slots, -1).contains(pair) && pair != removed by {
        let i = choose|i: int| #[trigger] live(slots, i, hole)
            && slots[i].key == pair.0 && slots[i].value == pair.1;
        assert(live(slots, i, -1));
        if pair == removed {
            assert(i == hole);
        }
    }
    assert forall|pair: (u32, usize)| #[trigger] pairs(slots, -1).contains(pair) && pair != removed
        implies after.contains(pair) by {
        let i = choose|i: int| #[trigger] live(slots, i, -1)
            && slots[i].key == pair.0 && slots[i].value == pair.1;
        assert(i != hole);
        assert(live(slots, i, hole));
    }
    assert forall|left: int, right: int| #[trigger] live(slots, left, hole)
        && #[trigger] live(slots, right, hole) && slots[left].key == slots[right].key
        implies left == right by {
        assert(live(slots, left, -1));
        assert(live(slots, right, -1));
    }
    assert forall|i: int, at: int| #[trigger] live(slots, i, hole) && 0 <= at < slots.len()
        && #[trigger] path_contains(slots.len() as int, bucket(slots[i].key, slots.len()), i, at)
        implies slots[at].occupied by {
        assert(live(slots, i, -1));
    }
}

pub(in crate::collections) proof fn shifted(
    prior: Seq<Slot>, after: Seq<Slot>, anchor: int, hole: int, curr: int,
)
    requires
        0 <= anchor < prior.len() <= usize::MAX,
        !prior[anchor].occupied,
        live(prior, hole, -1),
        live(prior, curr, hole),
        after == prior.update(hole, prior[curr]),
        unique(prior, hole),
        reaches(prior, hole),
        path_contains(prior.len() as int, bucket(prior[curr].key, prior.len()), curr, hole),
    ensures
        occupied_indices(after, 0) =~= occupied_indices(prior, 0),
        unique(after, curr),
        reaches(after, curr),
        pairs(after, curr) =~= pairs(prior, hole),
{
    assert forall|i: int| #[trigger] live(after, i, curr)
        implies live(prior, if i == hole { curr } else { i }, hole) by {}
    assert forall|i: int| #[trigger] live(prior, i, hole)
        implies live(after, if i == curr { hole } else { i }, curr) by {}
    assert forall|left: int, right: int| #[trigger] live(after, left, curr)
        && #[trigger] live(after, right, curr) && after[left].key == after[right].key
        implies left == right by {
        let prior_left = if left == hole { curr } else { left };
        let prior_right = if right == hole { curr } else { right };
        assert(prior[prior_left].key == prior[prior_right].key);
        assert(prior_left == prior_right);
    }
    assert forall|pair: (u32, usize)| #[trigger] pairs(after, curr).contains(pair)
        implies pairs(prior, hole).contains(pair) by {
        let i = choose|i: int| #[trigger] live(after, i, curr)
            && after[i].key == pair.0 && after[i].value == pair.1;
        let from = if i == hole { curr } else { i };
        assert(live(prior, from, hole));
        assert(prior[from].key == pair.0 && prior[from].value == pair.1);
    }
    assert forall|pair: (u32, usize)| #[trigger] pairs(prior, hole).contains(pair)
        implies pairs(after, curr).contains(pair) by {
        let i = choose|i: int| #[trigger] live(prior, i, hole)
            && prior[i].key == pair.0 && prior[i].value == pair.1;
        let to = if i == curr { hole } else { i };
        assert(live(after, to, curr));
        assert(after[to].key == pair.0 && after[to].value == pair.1);
    }
    assert forall|i: int, at: int| #[trigger] live(after, i, curr) && 0 <= at < after.len()
        && #[trigger] path_contains(after.len() as int, bucket(after[i].key, after.len()), i, at)
        implies after[at].occupied by {
        let from = if i == hole { curr } else { i };
        let home = bucket(after[i].key, after.len());
        let capacity = after.len() as int;
        assert(live(prior, from, hole));
        if i == hole {
            bucket_in_range(after[i].key, capacity as usize);
            assert(!path_contains(capacity, home, curr, anchor));
            assert(path_contains(capacity, home, curr, hole));
            assert(!path_contains(capacity, home, hole, anchor));
            in_linear_order(capacity, anchor, home, hole, at);
            path_order(prior, hole, anchor, curr, at);
        }
        assert(path_contains(capacity, home, from, at));
        assert(prior[at].occupied);
    }
}

pub(in crate::collections) proof fn close_hole(
    prior: Seq<Slot>, after: Seq<Slot>, hole: int, remaining: usize,
)
    requires
        live(prior, hole, -1),
        after == prior.update(hole, after[hole]),
        !after[hole].occupied,
        unique(prior, hole),
        reaches(prior, hole),
            occupied_indices(prior, 0).len() == remaining + 1,
        forall|i: int| #[trigger] live(prior, i, hole)
            ==> !#[trigger] path_contains(prior.len() as int, bucket(prior[i].key, prior.len()), i, hole),
    ensures valid(after, remaining), pairs(after, -1) =~= pairs(prior, hole),
{
    assert(occupied_indices(after, 0) =~= occupied_indices(prior, 0).remove(hole));
    assert forall|i: int| #[trigger] live(after, i, -1) == #[trigger] live(prior, i, hole) by {}
    assert forall|left: int, right: int| #[trigger] live(after, left, -1)
        && #[trigger] live(after, right, -1) && after[left].key == after[right].key
        implies left == right by {
        assert(live(prior, left, hole) && live(prior, right, hole));
    }
    assert forall|i: int, at: int| #[trigger] live(after, i, -1) && 0 <= at < after.len()
        && #[trigger] path_contains(after.len() as int, bucket(after[i].key, after.len()), i, at)
        implies after[at].occupied by {
        assert(live(prior, i, hole));
        assert(path_contains(prior.len() as int, bucket(prior[i].key, prior.len()), i, at));
        if at == hole {
            assert(false);
        }
    }
    assert forall|pair: (u32, usize)| #[trigger] pairs(after, -1).contains(pair)
        implies pairs(prior, hole).contains(pair) by {
        let i = choose|i: int| #[trigger] live(after, i, -1)
            && after[i].key == pair.0 && after[i].value == pair.1;
        assert(live(prior, i, hole));
    }
    assert forall|pair: (u32, usize)| #[trigger] pairs(prior, hole).contains(pair)
        implies pairs(after, -1).contains(pair) by {
        let i = choose|i: int| #[trigger] live(prior, i, hole)
            && prior[i].key == pair.0 && prior[i].value == pair.1;
        assert(live(after, i, -1));
    }
}

pub(in crate::collections) open spec fn processed(
    slots: Seq<Slot>, hole: int, curr: int, anchor: int,
) -> bool {
    forall|i: int| #[trigger] live(slots, i, hole)
        && distance(slots.len() as int, anchor, i) < scan_order(slots.len() as int, anchor, curr)
        ==> !#[trigger] path_contains(slots.len() as int, bucket(slots[i].key, slots.len()), i, hole)
}

pub(in crate::collections) proof fn processed_through_hole(
    slots: Seq<Slot>, hole: int, curr: int, anchor: int,
)
    requires
        0 <= anchor < slots.len() <= usize::MAX,
        !slots[anchor].occupied,
        live(slots, hole, -1),
        reaches(slots, hole),
        curr == advance(slots.len() as int, hole, 1),
    ensures
        scan_order(slots.len() as int, anchor, curr)
            == distance(slots.len() as int, anchor, hole) + 1,
        processed(slots, hole, curr, anchor),
{
    let capacity = slots.len() as int;
    assert forall|i: int| #[trigger] live(slots, i, hole)
        && distance(capacity, anchor, i) < scan_order(capacity, anchor, curr)
        implies !path_contains(capacity, bucket(slots[i].key, slots.len()), i, hole) by {
        assert(distance(capacity, anchor, i) < distance(capacity, anchor, hole));
        path_order(slots, hole, anchor, i, hole);
    }
}

pub(in crate::collections) proof fn scanned_one(
    before: Seq<Slot>, after: Seq<Slot>, old_hole: int, hole: int, prev: int, curr: int, anchor: int,
)
    requires
        before.len() == after.len(),
        0 <= anchor < after.len() <= usize::MAX,
        !after[anchor].occupied,
        live(before, prev, old_hole),
        live(after, hole, -1),
        0 <= old_hole < before.len(),
        distance(before.len() as int, anchor, old_hole) < distance(before.len() as int, anchor, prev),
        curr == advance(after.len() as int, prev, 1),
        reaches(after, hole),
        processed(before, old_hole, prev, anchor),
        if old_hole == hole {
            after == before
                && !path_contains(before.len() as int, bucket(before[prev].key, before.len()), prev, hole)
        } else {
            hole == prev
        },
    ensures
        scan_order(after.len() as int, anchor, curr) == distance(after.len() as int, anchor, prev) + 1,
        distance(after.len() as int, anchor, hole) < scan_order(after.len() as int, anchor, curr),
        processed(after, hole, curr, anchor),
{
    let capacity = after.len() as int;
    assert forall|i: int| #[trigger] live(after, i, hole)
        && distance(capacity, anchor, i) < scan_order(capacity, anchor, curr)
        implies !path_contains(capacity, bucket(after[i].key, after.len()), i, hole) by {
        if hole == prev {
            path_order(after, hole, anchor, i, hole);
        } else if i != prev {
            assert(live(before, i, old_hole));
            assert(distance(capacity, anchor, i) < distance(capacity, anchor, prev));
        }
    }
}

pub(in crate::collections) proof fn safe_to_close(
    slots: Seq<Slot>, hole: int, curr: int, anchor: int,
)
    requires
        0 <= anchor < slots.len() <= usize::MAX,
        0 <= curr < slots.len(),
        !slots[anchor].occupied,
        !slots[curr].occupied,
        live(slots, hole, -1),
        reaches(slots, hole),
        processed(slots, hole, curr, anchor),
        distance(slots.len() as int, anchor, hole) < scan_order(slots.len() as int, anchor, curr),
    ensures forall|i: int| #[trigger] live(slots, i, hole)
        ==> !#[trigger] path_contains(slots.len() as int, bucket(slots[i].key, slots.len()), i, hole),
{
    let capacity = slots.len() as int;
    assert forall|i: int| #[trigger] live(slots, i, hole)
        implies !path_contains(capacity, bucket(slots[i].key, slots.len()), i, hole) by {
        if distance(capacity, anchor, i) >= scan_order(capacity, anchor, curr)
            && path_contains(capacity, bucket(slots[i].key, slots.len()), i, hole) {
            path_order(slots, hole, anchor, i, hole);
            path_order(slots, hole, anchor, i, curr);
            assert(i != curr);
            assert(path_contains(capacity, bucket(slots[i].key, slots.len()), i, curr));
            assert(slots[curr].occupied);
        }
    }
}

pub(in crate::collections) proof fn probe_count_positive(slots: Seq<Slot>, index: int)
    requires live(slots, index, -1),
    ensures occupied_indices(slots, 0).len() > 0,
{
    assert(occupied_indices(slots, 0).contains(index));
}

pub(in crate::collections) open spec fn entries_after(slots: Seq<Slot>, start: int) -> Seq<(u32, usize)>
    decreases slots.len() - start,
{
    if start < 0 || start >= slots.len() {
        Seq::empty()
    } else if slots[start].occupied {
        seq![(slots[start].key, slots[start].value)] + entries_after(slots, start + 1)
    } else {
        entries_after(slots, start + 1)
    }
}

pub(in crate::collections) proof fn advance_iterator(slots: Seq<Slot>, start: int)
    requires 0 <= start < slots.len(),
    ensures
        if slots[start].occupied {
            entries_after(slots, start).len() == entries_after(slots, start + 1).len() + 1
                && entries_after(slots, start)[0] == (slots[start].key, slots[start].value)
                && entries_after(slots, start + 1) == entries_after(slots, start).drop_first()
        } else {
            entries_after(slots, start) == entries_after(slots, start + 1)
        },
{
    reveal_with_fuel(entries_after, 2);
    if slots[start].occupied {
        assert(entries_after(slots, start + 1) =~= entries_after(slots, start).drop_first());
    }
}

pub(in crate::collections) proof fn iterator_count(slots: Seq<Slot>, start: int)
    requires 0 <= start <= slots.len(),
    ensures entries_after(slots, start).len() == occupied_indices(slots, start).len(),
    decreases slots.len() - start,
{
    if start == slots.len() {
        assert(occupied_indices(slots, start) =~= Set::empty());
    } else {
        iterator_count(slots, start + 1);
        advance_iterator(slots, start);
        let tail = occupied_indices(slots, start + 1);
        assert(!tail.contains(start));
        if slots[start].occupied {
            assert(occupied_indices(slots, start) =~= tail.insert(start));
        } else {
            assert(occupied_indices(slots, start) =~= tail);
        }
    }
}

pub(in crate::collections) proof fn iterator_membership(slots: Seq<Slot>, start: int)
    requires 0 <= start <= slots.len(),
    ensures
        forall|pair: (u32, usize)| #[trigger] entries_after(slots, start).contains(pair)
            == (exists|i: int| start <= i && #[trigger] live(slots, i, -1)
                && (slots[i].key, slots[i].value) == pair),
        unique(slots, -1) ==> entries_after(slots, start).no_duplicates(),
    decreases slots.len() - start,
{
    if start < slots.len() {
        iterator_membership(slots, start + 1);
        let tail = entries_after(slots, start + 1);
        let head = (slots[start].key, slots[start].value);
        if slots[start].occupied {
            assert forall|pair: (u32, usize)| #[trigger] entries_after(slots, start).contains(pair)
                implies (exists|i: int| start <= i && #[trigger] live(slots, i, -1)
                    && (slots[i].key, slots[i].value) == pair) by {
                if pair == head {
                    assert(live(slots, start, -1));
                } else {
                    assert(tail.contains(pair));
                }
            }
            assert forall|pair: (u32, usize)| (exists|i: int| start <= i && #[trigger] live(slots, i, -1)
                    && (slots[i].key, slots[i].value) == pair)
                implies #[trigger] entries_after(slots, start).contains(pair) by {
                let i = choose|i: int| start <= i && #[trigger] live(slots, i, -1)
                    && (slots[i].key, slots[i].value) == pair;
                let position = if i == start {
                    0
                } else {
                    assert(tail.contains(pair));
                    let offset = choose|j: int| 0 <= j < tail.len() && #[trigger] tail[j] == pair;
                    offset + 1
                };
                let ordered = entries_after(slots, start);
                assert(0 <= position < ordered.len());
                assert(ordered[position] == pair);
            }
            if unique(slots, -1) {
                assert(live(slots, start, -1));
                if tail.contains(head) {
                    let i = choose|i: int| start < i && #[trigger] live(slots, i, -1)
                        && (slots[i].key, slots[i].value) == head;
                    assert(i == start);
                }
                assert(!tail.contains(head));
                assert(entries_after(slots, start).no_duplicates());
            }
        }
    }
}

impl IteratorSpecImpl for U32SlotMapIter<'_> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { self.verified_source() }

    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> { self.slot_entries() }

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(self.slot_entries().len(), |_: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> { Some(self.slot_entries().len()) }

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < self.slot_entries().len() { Some(self.slot_entries()[index]) } else { None }
    }

}

impl ExactSizeIteratorSpecImpl for U32SlotMapIter<'_> {
    open spec fn exact_len(&self) -> usize { self.reported_len() }
}

} // verus!
