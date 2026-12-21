// verus: proven
#[cfg(verus_keep_ghost)]
use super::super::verus::slab::{
    coherent_occupied_count, occupied_items, occupied_refs, occupied_refs_values,
};
use super::{Slab, Slot};
use vstd::prelude::*;

verus! {

impl<T> Slab<T> {
    pub closed spec fn entries_in_slot_order(&self) -> Seq<(usize, T)> {
        occupied_items(self.slots@, 0)
    }

    pub(super) proof fn slot_entries_model(&self)
        ensures self.entries_in_slot_order() == occupied_items(self.slots@, 0),
    {}

    /// Iterates over `(index, &T)` for every occupied slot in increasing index order.
    pub fn iter(&self) -> (iter: SlabIter<'_, T>)
        requires self.well_formed(),
        ensures iter.items() == self.entries_in_slot_order(), iter.reported_len() == self.size(),
    {
        let slots = self.slots.as_slice();
        let _len = slots.len();
        proof {
            coherent_occupied_count(self.slots@, self.vacancy_order(), self.size(), self.free_head);
            occupied_refs_values(slots@.as_ref(), 0);
            assert(slots@.as_ref().unref() =~= slots@);
        }
        SlabIter { slots, index: 0, remaining: self.len }
    }
}

/// Iterator over `(usize, &T)` entries in a [`Slab`].
pub struct SlabIter<'a, T> {
    pub(in crate::collections) slots: &'a [Slot<T>],
    pub(in crate::collections) index: usize,
    remaining: usize,
}

impl<'a, T> SlabIter<'a, T> {
    pub closed spec fn items(&self) -> Seq<(usize, T)> {
        occupied_items(self.slots@, self.index as nat)
    }

    pub closed spec fn remaining_pairs(&self) -> Seq<(usize, &'a T)> {
        occupied_refs(self.slots@.as_ref(), self.index as nat)
    }

    pub closed spec fn reported_len(&self) -> usize {
        self.remaining
    }

    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        &&& self.index + self.slots@.len() <= usize::MAX
        &&& self.remaining == self.items().len() == self.remaining_pairs().len()
    }
}

impl<'a, T> Iterator for SlabIter<'a, T> {
    type Item = (usize, &'a T);

    #[inline]
    fn next(&mut self) -> (item: Option<Self::Item>)
        ensures
            item.is_some() == (old(self).items().len() > 0),
            match item {
                Some((index, value)) => (index, *value) == old(self).items()[0]
                    && final(self).items() == old(self).items().skip(1)
                    && final(self).reported_len() + 1 == old(self).reported_len(),
                None => *final(self) == *old(self),
            },
    {
        proof { use_type_invariant(&*self); }
        if self.remaining == 0 {
            return None;
        }
        let ghost original = self.items();
        let ghost original_pairs = self.remaining_pairs();
        let mut slots = self.slots;
        let mut index = self.index;
        while !slots.is_empty()
            invariant
                0 < self.remaining == original.len() == original_pairs.len(),
                *self == *old(self),
                index + slots@.len() <= usize::MAX,
                occupied_items(slots@, index as nat) == original,
                occupied_refs(slots@.as_ref(), index as nat) == original_pairs,
                original == old(self).items(),
                original_pairs == old(self).remaining_pairs(),
            decreases slots@.len(),
        {
            let (slot, tail) = slots.split_first().expect("the slice is nonempty");
            proof {
                assert(slots@.as_ref()[0] == slot);
                assert(slots@.as_ref().skip(1) =~= tail@.as_ref());
            }
            let at = index;
            index += 1;
            slots = tail;
            if let Slot::Occupied(value) = slot {
                proof {
                    assert(occupied_refs(slots@.as_ref(), index as nat) == original_pairs.drop_first());
                    assert(Seq::new(original_pairs.len(), |_: int| true).drop_first()
                        =~= Seq::new(occupied_refs(slots@.as_ref(), index as nat).len(), |_: int| true));
                }
                *self = Self { slots, index, remaining: self.remaining - 1 };
                return Some((at, value));
            }
        }
        assert(false);
        None
    }

    #[inline]
    fn size_hint(&self) -> (hint: (usize, Option<usize>))
        ensures hint == (self.reported_len(), Some(self.reported_len())), hint.0 == self.items().len(),
    {
        proof { use_type_invariant(self); }
        (self.remaining, Some(self.remaining))
    }
}

impl<T> ExactSizeIterator for SlabIter<'_, T> {
    #[inline]
    fn len(&self) -> (len: usize)
        ensures len == self.reported_len(), len == self.items().len(),
    {
        proof { use_type_invariant(self); }
        self.remaining
    }
}

} // verus!
