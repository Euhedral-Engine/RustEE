// verus: proven
use super::padded_index::PaddedLayout;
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

    pub(crate) fn new<F: Fn(usize) -> A>(
        length: usize,
        logical_indexing: bool,
        pad128: bool,
        initialize: F,
    ) -> (slots: Self)
        requires
            length <= (i32::MAX as usize) / 2,
            forall|index: usize| #[trigger] call_requires(initialize, (index,)),
        ensures
            slots.valid(),
            slots.layout().logical_length() == length,
            slots.layout().uses_logical_indices() == logical_indexing,
            forall|index: int| 0 <= index < slots.values().len()
                ==> #[trigger] call_ensures(initialize, (index as usize,), slots.values()[index]),
    {
        Self::from_layout(PaddedLayout::new(length, logical_indexing, pad128), initialize)
    }

    pub(crate) fn from_layout<F: Fn(usize) -> A>(
        layout: PaddedLayout,
        initialize: F,
    ) -> (slots: Self)
        requires
            layout.valid(),
            forall|index: usize| #[trigger] call_requires(initialize, (index,)),
        ensures
            slots.valid(),
            slots.layout() == layout,
            forall|index: int| 0 <= index < slots.values().len()
                ==> #[trigger] call_ensures(initialize, (index as usize,), slots.values()[index]),
    {
        let physical_length = layout.physical_len();
        let mut array = Vec::with_capacity(physical_length);
        let mut index = 0;
        while index < physical_length
            invariant
                array@.len() == index,
                index <= physical_length,
                forall|i: usize| #[trigger] call_requires(initialize, (i,)),
                forall|i: int| 0 <= i < index
                    ==> #[trigger] call_ensures(initialize, (i as usize,), array@[i]),
            decreases physical_length - index,
        {
            let value = initialize(index);
            array.push(value);
            index += 1;
        }
        Self { layout, array }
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
        ensures length == self.layout().logical_length(),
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

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/atomics/padded_slots.rs"]
mod tests;
