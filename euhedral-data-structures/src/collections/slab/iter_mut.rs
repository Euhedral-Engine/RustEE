// verus: proven
use super::super::vec_support::vec_as_mut_slice;
#[cfg(verus_keep_ghost)]
use super::super::verus::slab::{coherent_occupied_count, occupied_items};
use super::{Slab, Slot};
use std::mem::replace;
use vstd::prelude::*;

verus! {

impl<T> Slab<T> {
    /// Iterates over `(index, &mut T)` for every occupied slot in increasing index order.
    pub fn iter_mut(&mut self) -> (iter: SlabIterMut<'_, T>)
        requires old(self).well_formed(),
        ensures
            iter.items() == old(self).entries_in_slot_order(),
            iter.current_values() == old(self).slots_model(),
            iter.reported_len() == old(self).size(),
            iter.slot_index() == 0,
            final(self).slots_model() == iter.future_values(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            final(self).size() == old(self).size(),
            final(self).vacancy_order() == old(self).vacancy_order(),
    {
        let remaining = self.len;
        let _len = self.slots.len();
        proof {
            self.slot_entries_model();
            coherent_occupied_count(self.slots@, self.vacancy_order(), self.size(), self.free_head);
        }
        let slots = vec_as_mut_slice(&mut self.slots);
        SlabIterMut { slots: Some(slots), index: 0, remaining }
    }
}

/// Mutable iterator over `(usize, &mut T)` entries in a [`Slab`].
pub struct SlabIterMut<'a, T> {
    slots: Option<&'a mut [Slot<T>]>,
    index: usize,
    remaining: usize,
}

impl<'a, T> SlabIterMut<'a, T> {
    closed spec fn slots_now(&self) -> Seq<Slot<T>> {
        match self.slots {
            Some(slots) => slots@,
            None => Seq::empty(),
        }
    }

    #[verifier::prophetic]
    closed spec fn slots_later(&self) -> Seq<Slot<T>> {
        match self.slots {
            Some(slots) => final(slots)@,
            None => Seq::empty(),
        }
    }

    pub closed spec fn items(&self) -> Seq<(usize, T)> {
        occupied_items(self.slots_now(), self.index as nat)
    }

    pub closed spec fn current_values(&self) -> Seq<Option<T>> {
        self.slots_now().map_values(|slot: Slot<T>| match slot {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        })
    }

    #[verifier::prophetic]
    pub closed spec fn future_values(&self) -> Seq<Option<T>> {
        self.slots_later().map_values(|slot: Slot<T>| match slot {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        })
    }

    pub closed spec fn slot_index(&self) -> usize {
        self.index
    }

    pub closed spec fn reported_len(&self) -> usize {
        self.remaining
    }

    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        &&& self.index + self.slots_now().len() <= usize::MAX
        &&& self.items().len() == self.remaining
    }
}

impl<'a, T> Iterator for SlabIterMut<'a, T> {
    type Item = (usize, &'a mut T);

    #[inline]
    fn next(&mut self) -> (item: Option<Self::Item>)
        ensures
            item.is_some() == (old(self).items().len() > 0),
            match item {
                Some((index, value)) => {
                    let offset = index as int - old(self).slot_index() as int;
                    &&& (index, *value) == old(self).items()[0]
                    &&& final(self).items() == old(self).items().skip(1)
                    &&& final(self).reported_len() + 1 == old(self).reported_len()
                    &&& final(self).slot_index() == index + 1
                    &&& final(self).current_values() == old(self).current_values().skip(offset + 1)
                    &&& old(self).future_values() == old(self).current_values().take(offset)
                        + seq![Some(*final(value))] + final(self).future_values()
                },
                None => *final(self) == *old(self),
            },
    {
        proof { use_type_invariant(&*self); }
        if self.remaining == 0 {
            return None;
        }
        let ghost original = self.items();
        let ghost original_slots = self.slots_now();
        let ghost future = self.slots_later();
        let ghost first = self.index;
        let state = replace(self, Self { slots: None, index: 0, remaining: 0 });
        let mut slots = state.slots.expect("an occupied slot remains");
        let mut index = state.index;
        let remaining = state.remaining;
        loop
            invariant
                0 < remaining == original.len() == old(self).reported_len(),
                original == old(self).items(),
                original_slots == old(self).slots_now(),
                future == old(self).slots_later(),
                first == old(self).index,
                first <= index,
                index + slots@.len() <= usize::MAX,
                index as int - first as int + slots@.len() == original_slots.len(),
                occupied_items(slots@, index as nat) == original,
                original_slots.skip(index as int - first as int) == slots@,
                future == original_slots.take(index as int - first as int) + final(slots)@,
            decreases slots@.len(),
        {
            let ghost before = slots@;
            let ghost offset = index as int - first as int;
            let _length = slots.len();
            proof {
                assert(before.len() > 0);
                assert(0 <= offset < original_slots.len());
                assert(before[0] == original_slots[offset]);
            }
            let (slot, tail) = slots.split_first_mut().expect("an occupied slot remains");
            let at = index;
            index += 1;
            slots = tail;
            let ghost predicted = *final(slot);
            let ghost tail_future = final(slots)@;
            proof {
                assert(slots@ == before.skip(1));
                assert(slots@.len() == original_slots.len() - offset - 1);
                assert forall|i: int| 0 <= i < slots@.len() implies
                    (#[trigger] slots@[i]) == original_slots[i + offset + 1] by {
                    assert(slots@[i] == before[i + 1]);
                }
                assert(slots@ =~= original_slots.skip(offset + 1));
                assert(future =~= original_slots.take(offset) + seq![predicted] + tail_future);
            }
            match slot {
                Slot::Occupied(value) => {
                    proof {
                        assert(predicted == Slot::Occupied(*final(value)));
                        assert((at, *value) == original[0]);
                    }
                    *self = Self { slots: Some(slots), index, remaining: remaining - 1 };
                    proof {
                        assert(self.slots_now() =~= original_slots.skip(offset + 1));
                        assert(self.slots_later() == tail_future);
                        assert(self.current_values() =~= old(self).current_values().skip(offset + 1));
                        assert(old(self).future_values() =~= old(self).current_values().take(offset)
                            + seq![Some(*final(value))] + self.future_values());
                    }
                    return Some((at, value));
                }
                _vacant => {
                    proof {
                        assert(predicted == before[0]);
                        assert(original_slots[offset] == predicted);
                        let advanced = original_slots.take(offset).push(predicted);
                        assert forall|i: int| 0 <= i < advanced.len() implies
                            (#[trigger] advanced[i]) == original_slots[i] by {
                            if i < offset {
                                assert(advanced[i] == original_slots.take(offset)[i]);
                            }
                        }
                        assert(advanced =~= original_slots.take(offset + 1));
                    }
                },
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

impl<T> ExactSizeIterator for SlabIterMut<'_, T> {
    #[inline]
    fn len(&self) -> (len: usize)
        ensures len == self.reported_len(), len == self.items().len(),
    {
        proof { use_type_invariant(self); }
        self.remaining
    }
}

} // verus!
