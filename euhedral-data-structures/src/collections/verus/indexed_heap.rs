// verus: proven
//! Ordering and position invariants for the indexed heap.

use std::cmp::Ordering;
use vstd::prelude::*;

use super::super::indexed_heap::IndexedHeapIter;
use super::indexed_heap_std::{compare, models_rust_comparisons};
use vstd::std_specs::iter::ExactSizeIteratorSpecImpl;
use vstd::std_specs::iter::IteratorSpecImpl;

verus! {

pub open spec fn lawful_keys<K: Ord>() -> bool {
    &&& models_rust_comparisons::<K>()
    &&& forall|a: K, b: K| (#[trigger] compare(a, b) == Ordering::Less) == !le(b, a)
    &&& forall|a: K, b: K, c: K| #[trigger] le(a, b) && #[trigger] le(b, c) ==> le(a, c)
}

pub open spec fn le<K: Ord>(a: K, b: K) -> bool {
    compare(a, b) != Ordering::Greater
}

pub(in crate::collections) open spec fn swapped<T>(values: Seq<T>, first: int, second: int) -> Seq<T> {
    values.update(first, values[second]).update(second, values[first])
}

pub open spec fn parent(i: int) -> int {
    (i - 1) / 2
}

pub open spec fn edge<K: Ord>(entries: Seq<(usize, K)>, i: int) -> bool {
    le(entries[parent(i)].1, entries[i].1)
}

pub open spec fn heap_order<K: Ord>(entries: Seq<(usize, K)>) -> bool {
    forall|i: int| 0 < i < entries.len() ==> #[trigger] edge(entries, i)
}

pub(in crate::collections) open spec fn below<K: Ord>(entries: Seq<(usize, K)>, gap: int) -> bool {
    forall|i: int| 0 < i < entries.len() && parent(i) == gap ==> #[trigger] edge(entries, i)
}

// Order across the gap permits either adjacent node to take its place.
pub(in crate::collections) open spec fn repairable<K: Ord>(entries: Seq<(usize, K)>, gap: int) -> bool {
    &&& 0 <= gap < entries.len()
    &&& forall|i: int| 0 < i < entries.len() && i != gap && parent(i) != gap
        ==> #[trigger] edge(entries, i)
    &&& forall|i: int| 0 < i < entries.len() && parent(i) == gap && gap > 0
        ==> le(entries[parent(gap)].1, #[trigger] entries[i].1)
}

pub(in crate::collections) proof fn repaired<K: Ord>(entries: Seq<(usize, K)>, gap: int)
    requires repairable(entries, gap), gap == 0 || edge(entries, gap), below(entries, gap)
    ensures heap_order(entries)
{
    assert forall|i: int| 0 < i < entries.len() implies #[trigger] edge(entries, i) by {};
}

pub(in crate::collections) proof fn root_minimum<K: Ord>(entries: Seq<(usize, K)>, i: int)
    requires lawful_keys::<K>(), heap_order(entries), 0 <= i < entries.len()
    ensures le(entries[0].1, entries[i].1)
    decreases i
{
    if i > 0 {
        assert(0 <= parent(i) < i);
        root_minimum(entries, parent(i));
        assert(edge(entries, i));
    }
}

pub(in crate::collections) proof fn move_up<K: Ord>(before: Seq<(usize, K)>, gap: int)
    requires lawful_keys::<K>(), repairable(before, gap), gap > 0, !edge(before, gap)
    ensures
        repairable(swapped(before, gap, parent(gap)), parent(gap)),
        below(swapped(before, gap, parent(gap)), parent(gap)),
{
    let upper = parent(gap);
    let after = swapped(before, gap, upper);
    assert(0 <= upper < gap);
    assert(le(before[gap].1, before[upper].1));
    assert forall|i: int| 0 < i < after.len() && i != upper && parent(i) != upper
        implies #[trigger] edge(after, i) by {
        if parent(i) == gap {
            assert(le(before[upper].1, before[i].1));
        } else {
            assert(edge(before, i));
        }
    }
    assert forall|i: int| 0 < i < after.len() && parent(i) == upper && upper > 0
        implies le(after[parent(upper)].1, #[trigger] after[i].1) by {
        if i == gap {
            assert(edge(before, upper));
        } else {
            assert(edge(before, i));
            assert(edge(before, upper));
        }
    }
    assert forall|i: int| 0 < i < after.len() && parent(i) == upper
        implies #[trigger] edge(after, i) by {
        if i != gap {
            assert(edge(before, i));
        }
    }
}

pub(in crate::collections) proof fn move_down<K: Ord>(before: Seq<(usize, K)>, gap: int, child: int)
    requires
        lawful_keys::<K>(), repairable(before, gap),
        gap == 0 || edge(before, gap),
        0 < child < before.len(), parent(child) == gap, !edge(before, child),
        forall|i: int| 0 < i < before.len() && parent(i) == gap
            ==> le(before[child].1, #[trigger] before[i].1),
    ensures
        repairable(swapped(before, gap, child), child),
        edge(swapped(before, gap, child), child),
{
    let after = swapped(before, gap, child);
    assert(0 <= gap < child);
    assert(le(before[child].1, before[gap].1));
    assert forall|i: int| 0 < i < after.len() && i != child && parent(i) != child
        implies #[trigger] edge(after, i) by {
        if i == gap {
            assert(le(before[parent(gap)].1, before[child].1));
        } else if parent(i) == gap {
            assert(le(before[child].1, before[i].1));
        } else {
            assert(edge(before, i));
        }
    }
    assert forall|i: int| 0 < i < after.len() && parent(i) == child
        implies le(after[parent(child)].1, #[trigger] after[i].1) by {
        assert(edge(before, i));
    }
}

pub(in crate::collections) open spec fn positions_match<K>(
    entries: Seq<(usize, K)>, positions: Seq<usize>, absent: usize,
) -> bool {
    &&& entries.len() <= absent
    &&& forall|i: int| 0 <= i < entries.len() ==> {
        &&& #[trigger] entries[i].0 < positions.len()
        &&& positions[entries[i].0 as int] == i
    }
    &&& forall|slot: int| 0 <= slot < positions.len() && #[trigger] positions[slot] != absent ==> {
        &&& positions[slot] < entries.len()
        &&& entries[positions[slot] as int].0 == slot
    }
}


pub(in crate::collections) proof fn entry_room<K>(
    entries: Seq<(usize, K)>, positions: Seq<usize>, absent: usize,
)
    requires positions_match(entries, positions, absent), positions.len() <= usize::MAX
    ensures
        forall|slot: usize| slot < positions.len() && #[trigger] positions[slot as int] == absent
            ==> entries.len() < positions.len(),
{
    let used = entries.map_values(|e: (usize, K)| e.0);
    let slots = Seq::new(positions.len(), |i: int| i as usize);
    assert forall|i: int, j: int| 0 <= i < used.len() && 0 <= j < used.len() && i != j
        implies #[trigger] used[i] != #[trigger] used[j] by {
        assert(positions[entries[i].0 as int] == i);
        assert(positions[entries[j].0 as int] == j);
    }
    assert(slots.no_duplicates());
    used.unique_seq_to_set();
    slots.unique_seq_to_set();
    let occupied = used.to_set();
    let available = slots.to_set();
    assert forall|slot: usize| #[trigger] occupied.contains(slot) implies available.contains(slot) by {
        let idx = choose|idx: int| 0 <= idx < used.len() && #[trigger] used[idx] == slot;
        assert(positions[entries[idx].0 as int] == idx);
        assert(slots[slot as int] == slot);
    }
    assert(occupied.subset_of(available));
    assert forall|slot: usize| slot < positions.len() && #[trigger] positions[slot as int] == absent
        implies entries.len() < positions.len() by {
        assert(slots[slot as int] == slot);
        if occupied.contains(slot) {
            let idx = choose|idx: int| 0 <= idx < used.len() && #[trigger] used[idx] == slot;
            assert(positions[entries[idx].0 as int] == idx);
        }
        occupied.lemma_subset_not_in_lt(available, slot);
    }
}

pub(in crate::collections) open spec fn contents<K>(
    entries: Seq<(usize, K)>, positions: Seq<usize>, absent: usize,
) -> IMap<usize, K> {
    IMap::new(
        |slot: usize| slot < positions.len() && positions[slot as int] != absent,
        |slot: usize| entries[positions[slot as int] as int].1,
    )
}


pub(in crate::collections) proof fn appended_leaf<K: Ord>(
    before: Seq<(usize, K)>, entry: (usize, K),
)
    requires heap_order(before)
    ensures repairable(before.push(entry), before.len() as int),
        below(before.push(entry), before.len() as int)
{
    let after = before.push(entry);
    assert forall|i: int| 0 < i < before.len() implies #[trigger] edge(after, i) by {
        assert(edge(before, i));
    }
    assert forall|i: int| 0 < i < after.len() implies parent(i) < before.len() by {};
}

pub(in crate::collections) proof fn ordered_without_last<K: Ord>(before: Seq<(usize, K)>)
    requires heap_order(before), before.len() > 0
    ensures heap_order(before.drop_last())
{
    let after = before.drop_last();
    assert forall|i: int| 0 < i < after.len() implies #[trigger] edge(after, i) by {
        assert(edge(before, i));
    }
}

pub(in crate::collections) proof fn changed_key<K: Ord>(
    before: Seq<(usize, K)>, after: Seq<(usize, K)>, idx: int,
)
    requires
        lawful_keys::<K>(), heap_order(before), 0 <= idx < before.len(),
        after.len() <= before.len(), idx < after.len(),
        forall|i: int| 0 <= i < after.len() && i != idx ==> #[trigger] after[i] == before[i],
    ensures
        repairable(after, idx),
        le(after[idx].1, before[idx].1) ==> below(after, idx),
        le(before[idx].1, after[idx].1) ==> idx == 0 || edge(after, idx),
{
    assert forall|i: int| 0 < i < after.len() && i != idx && parent(i) != idx
        implies #[trigger] edge(after, i) by {
        assert(edge(before, i));
    }
    assert forall|i: int| 0 < i < after.len() && parent(i) == idx && idx > 0
        implies le(after[parent(idx)].1, #[trigger] after[i].1) by {
        assert(edge(before, i));
        assert(edge(before, idx));
    }
    if le(after[idx].1, before[idx].1) {
        assert forall|i: int| 0 < i < after.len() && parent(i) == idx
            implies #[trigger] edge(after, i) by {
            assert(edge(before, i));
        }
    }
    if idx > 0 && le(before[idx].1, after[idx].1) {
        assert(edge(before, idx));
    }
}


impl<'a, K> IteratorSpecImpl for IndexedHeapIter<'a, K> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> {
        self.remaining_pairs()
    }

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(self.inner_remaining().len(), |i: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> {
        self.inner_decrease()
    }

    #[verifier::prophetic]
    open spec fn peek(&self, _index: int) -> Option<Self::Item> {
        None
    }
}

impl<'a, K> ExactSizeIteratorSpecImpl for IndexedHeapIter<'a, K> {
    open spec fn exact_len(&self) -> usize {
        self.inner_decrease().unwrap() as usize
    }
}

} // verus!
