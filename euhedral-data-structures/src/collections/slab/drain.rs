// verus: proven
#[cfg(verus_keep_ghost)]
use super::super::vec_support::drain_items;
use super::super::vec_support::{WholeVecDrain, vec_drain_all, vec_drain_next};
#[cfg(verus_keep_ghost)]
use super::super::verus::slab::{coherent_occupied_count, occupied_items};
use super::{NONE, Slab, Slot};
use std::mem::replace;
use vstd::prelude::*;

verus! {

impl<T> Slab<T> {
    /// Removes and yields `(index, T)` for every occupied slot, leaving the slab empty while
    /// retaining its allocated capacity.
    ///
    /// Dropping the iterator before completion drops the remaining values and leaves the slab empty.
    pub fn drain(&mut self) -> (drain: SlabDrain<'_, T>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).size() == 0,
            final(self).slots_model().len() == 0,
            final(self).vacancy_order().len() == 0,
            final(self).reserved_slots() == old(self).reserved_slots(),
            drain.items() == old(self).entries_in_slot_order(),
            drain.reported_len() == old(self).size(),
    {
        let remaining = self.len;
        let _slots = self.slots.len();
        proof {
            coherent_occupied_count(self.slots@, self.vacancy_order(), self.size(), self.free_head);
            self.slot_entries_model();
        }
        self.free_head = NONE;
        self.len = 0;
        self.clear_vacant_slots();
        SlabDrain { inner: Some(vec_drain_all(&mut self.slots)), index: 0, remaining }
    }
}

/// Draining iterator over `(usize, T)` entries in a [`Slab`].
#[verifier::reject_recursive_types(T)]
pub struct SlabDrain<'a, T> {
    inner: Option<WholeVecDrain<'a, Slot<T>>>,
    index: usize,
    remaining: usize,
}

impl<'a, T> SlabDrain<'a, T> {
    pub closed spec fn items(&self) -> Seq<(usize, T)> {
        match self.inner {
            Some(inner) => occupied_items(drain_items(inner), self.index as nat),
            None => Seq::empty(),
        }
    }

    pub closed spec fn reported_len(&self) -> usize {
        self.remaining
    }

    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        &&& self.inner is Some ==> self.index + drain_items(self.inner.unwrap()).len() <= usize::MAX
        &&& self.items().len() == self.remaining
    }
}

impl<T> Iterator for SlabDrain<'_, T> {
    type Item = (usize, T);

    #[inline]
    fn next(&mut self) -> (item: Option<Self::Item>)
        ensures
            item.is_some() == (old(self).items().len() > 0),
            match item {
                Some(entry) => entry == old(self).items()[0]
                    && final(self).items() == old(self).items().skip(1)
                    && final(self).reported_len() + 1 == old(self).reported_len(),
                None => *final(self) == *old(self),
            },
    {
        proof { use_type_invariant(&*self); }
        if self.remaining == 0 {
            return None;
        }
        let ghost initial = self.items();
        let state = replace(self, Self { inner: None, index: 0, remaining: 0 });
        let mut inner = state.inner.expect("an occupied slot remains");
        let mut index = state.index;
        let remaining = state.remaining;
        loop
            invariant
                0 < remaining == initial.len(),
                initial == old(self).items(),
                remaining == old(self).reported_len(),
                index + drain_items(inner).len() <= usize::MAX,
                occupied_items(drain_items(inner), index as nat) == initial,
            decreases drain_items(inner).len(),
        {
            let ghost entries = drain_items(inner);
            let slot = vec_drain_next(&mut inner).expect("an occupied slot remains");
            let at = index;
            index += 1;
            match slot {
                Slot::Occupied(value) => {
                    proof {
                        assert(Seq::new(initial.len(), |_: int| true).drop_first()
                            =~= Seq::new(occupied_items(drain_items(inner), index as nat).len(), |_: int| true));
                    }
                    *self = Self { inner: Some(inner), index, remaining: remaining - 1 };
                    return Some((at, value));
                }
                _vacant => {},
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (hint: (usize, Option<usize>))
        ensures hint == (self.reported_len(), Some(self.reported_len())), hint.0 == self.items().len(),
    {
        proof { use_type_invariant(self); }
        (self.remaining, Some(self.remaining))
    }
}

impl<T> ExactSizeIterator for SlabDrain<'_, T> {
    #[inline]
    fn len(&self) -> (len: usize)
        ensures len == self.reported_len(), len == self.items().len(),
    {
        proof { use_type_invariant(self); }
        self.remaining
    }
}

} // verus!
