// verus: proven
#[cfg(verus_keep_ghost)]
use super::atomic_long::{WordCursors, WordKey};
use super::padded_index::PaddedLayout;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::padded_index::raw_index;

verus! {

/// Fixed storage whose immutable layout distinguishes logical elements from physical slots.
#[verifier::accept_recursive_types(A)]
pub(crate) struct PaddedSlots<A> {
    layout: PaddedLayout,
    pub(crate) array: Vec<A>,
}

impl<A> PaddedSlots<A> {
    pub closed spec fn valid(&self) -> bool {
        self.layout.valid() && self.array@.len() == self.layout.physical_length()
    }

    pub closed spec fn layout(&self) -> PaddedLayout {
        self.layout
    }

    pub closed spec fn values(&self) -> Seq<A> {
        self.array@
    }

    pub proof fn geometry(&self)
        requires self.valid(),
        ensures self.layout().valid(), self.values().len() == self.layout().physical_length(),
    {
    }

    pub(crate) fn from_initialized(layout: PaddedLayout, array: Vec<A>) -> (slots: Self)
        requires layout.valid(), array@.len() == layout.physical_length(),
        ensures slots.valid(), slots.layout() == layout, slots.values() == array@,
        opens_invariants none
    no_unwind
    {
        Self { layout, array }
    }

    #[inline]
    pub(crate) fn length(&self) -> (length: usize)
        ensures length == self.layout().logical_length(), self.valid() ==> length <= i32::MAX as usize,
        opens_invariants none
    no_unwind
    {
        self.layout.len()
    }

    #[inline]
    pub(crate) fn logical_indexing(&self) -> (is_logical: bool)
        ensures is_logical == self.layout().uses_logical_indices(),
        opens_invariants none
    no_unwind
    {
        self.layout.logical_indexing()
    }

    #[inline]
    pub(crate) fn slot(&self, index: usize) -> (slot: &A)
        requires self.valid(), self.layout().resolve(index).is_some(),
        ensures *slot == self.values()[self.layout().resolve(index).unwrap()],
            0 <= self.layout().resolve(index).unwrap() < self.values().len(),
        opens_invariants none
    no_unwind
    {
        let Some(physical) = self.layout.slot(index) else {
            if self.layout.logical_indexing() {
                panic!("Index {index} out of bounds for length {}", self.layout.len());
            }
            panic!(
                "index out of bounds: the len is {} but the index is {index}",
                self.layout.physical_len(),
            );
        };
        &self.array.as_slice()[physical]
    }

    #[inline]
    pub(crate) fn logical_slot(&self, index: usize) -> (slot: &A)
        requires self.valid(), index < self.layout().logical_length(),
        ensures *slot == self.values()[self.layout().logical_index(index as int)],
            0 <= self.layout().logical_index(index as int) < self.values().len(),
        opens_invariants none
    no_unwind
    {
        &self.array.as_slice()[self.layout.logical_slot(index)]
    }

    #[inline]
    pub(crate) fn physical_slot_for_raw(&self, raw: i64) -> (slot: &A)
        requires self.valid(), self.layout().logical_length() > 0,
        ensures {
            let index = raw_index(raw, self.layout().logical_length());
            &&& 0 <= index < self.layout().logical_length()
            &&& 0 <= self.layout().logical_index(index) < self.values().len()
            &&& *slot == self.values()[self.layout().logical_index(index)]
        },
        opens_invariants none
    no_unwind
    {
        &self.array.as_slice()[self.physical_idx_for_raw(raw)]
    }

    #[inline]
    pub(crate) fn physical_idx_for_raw(&self, raw: i64) -> (physical: usize)
        requires self.valid(), self.layout().logical_length() > 0,
        ensures
            physical == self.layout().logical_index(raw_index(raw, self.layout().logical_length())),
            physical < self.layout().physical_length(),
            0 <= raw_index(raw, self.layout().logical_length()) < self.layout().logical_length(),
        opens_invariants none
    no_unwind
    {
        let Some(physical) = self.layout.slot_for_raw(raw) else {
            panic!("cannot map an index onto an empty array");
        };
        physical
    }
}

/// Changing one word leaves every other permission usable at the new view.
pub(crate) proof fn retain_others<T>(
    layout: PaddedLayout, physical: spec_fn(int) -> WordKey<T>,
    index: int, before: WordCursors<T>, after: WordCursors<T>,
    earlier: ThreadView, later: ThreadView,
)
    requires
        later.contains(earlier),
        forall|p: int| 0 <= p < layout.physical_length() ==> {
            &&& #[trigger] physical(p).ready(before, earlier)
            &&& physical(p).index == p
        },
        0 <= index < layout.physical_length(),
        physical(index).ready(after, later),
        before.remove(index) == after.remove(index),
    ensures
        forall|p: int| 0 <= p < layout.physical_length() ==> #[trigger] physical(p).ready(after, later),
        forall|p: int| p != index && #[trigger] before.dom().contains(p)
            ==> after.dom().contains(p) && after[p] == before[p],
{
    assert forall|p: int| p != index && #[trigger] before.dom().contains(p)
        implies after.dom().contains(p) && after[p] == before[p] by {
        assert(before.remove(index).dom().contains(p));
        assert(after.remove(index).dom().contains(p));
        assert(after.dom().contains(p));
        assert(before.remove(index)[p] == before[p]);
        assert(after.remove(index)[p] == after[p]);
    }
    assert forall|p: int| 0 <= p < layout.physical_length()
        implies #[trigger] physical(p).ready(after, later) by {
        if p != index {
            assert(physical(p).ready(before, earlier));
            assert(physical(p).index == p);
            physical(p).preserve(before, after, earlier, later);
        }
    }
}

/// A prefix fill leaves the suffix and all physical padding untouched.
pub open spec fn untouched<T>(
    layout: PaddedLayout, before: WordCursors<T>, after: WordCursors<T>, length: int,
) -> bool {
    &&& forall|i: int| length <= i < layout.logical_length() ==> {
        let p = #[trigger] layout.logical_index(i);
        before.dom().contains(p) ==> after.dom().contains(p) && after[p] == before[p]
    }
    &&& forall|p: int| 0 <= p < layout.physical_length()
        && !layout.element_position(p) && #[trigger] before.dom().contains(p)
        ==> after.dom().contains(p) && after[p] == before[p]
}

pub(crate) proof fn extend_fill<T>(
    layout: PaddedLayout, logical: spec_fn(int) -> WordKey<T>,
    index: int, start: WordCursors<T>, before: WordCursors<T>, after: WordCursors<T>,
    earlier: ThreadView, later: ThreadView, value: T,
)
    requires
        layout.valid(), 0 <= index < layout.logical_length(),
        forall|i: int| 0 <= i <= index ==> {
            &&& #[trigger] logical(i).ready(before, earlier)
            &&& logical(i).index == layout.logical_index(i)
        },
        untouched(layout, start, before, index),
        forall|i: int| 0 <= i < index ==> #[trigger] logical(i).observed(before, value),
        logical(index).ready(after, later),
        logical(index).wrote(before, after, value),
    ensures
        untouched(layout, start, after, index + 1),
        forall|i: int| 0 <= i < index + 1 ==> #[trigger] logical(i).observed(after, value),
{
    let p = layout.logical_index(index);
    assert(layout.element_position(p));
    assert(logical(index).ready(before, earlier));
    assert(logical(index).index == p);
    assert(before.remove(p) == after.remove(p));
    assert(after.dom() == before.dom());
    assert(logical(index).observed(after, value));
    assert forall|i: int| 0 <= i < index + 1
        implies #[trigger] logical(i).observed(after, value) by {
        if i != index {
            let q = layout.logical_index(i);
            layout.ordered_positions(i, index);
            assert(q != p);
            assert(logical(i).observed(before, value));
            if logical(i).ordered() {
                assert(logical(i).ready(before, earlier));
                assert(before.remove(p)[q] == before[q]);
                assert(after.remove(p)[q] == after[q]);
            }
        }
    }
    assert forall|i: int| index + 1 <= i < layout.logical_length() implies {
        let q = #[trigger] layout.logical_index(i);
        start.dom().contains(q) ==> after.dom().contains(q) && after[q] == start[q]
    } by {
        layout.ordered_positions(index, i);
        let q = layout.logical_index(i);
        if start.dom().contains(q) {
            assert(before.dom().contains(q) && before[q] == start[q]);
            assert(before.remove(p)[q] == before[q]);
            assert(after.remove(p)[q] == after[q]);
        }
    }
    assert forall|q: int| 0 <= q < layout.physical_length()
        && !layout.element_position(q) && #[trigger] start.dom().contains(q)
        implies after.dom().contains(q) && after[q] == start[q] by {
        assert(before.dom().contains(q) && before[q] == start[q]);
        assert(q != p);
        assert(before.remove(p)[q] == before[q]);
        assert(after.remove(p)[q] == after[q]);
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/atomics/padded_slots.rs"]
mod tests;
