// verus: proven
use super::super::vec_support::vec_as_mut_slice;
#[cfg(verus_keep_ghost)]
use super::super::verus::slab::{coherent, coherent_occupied_count, next_free, occupied_items};
use super::{Slab, Slot};
use std::mem::replace;
use vstd::prelude::*;

verus! {

closed spec fn slot_link<T>(slot: Slot<T>) -> Option<usize> {
    match slot {
        Slot::Occupied(_) => None,
        Slot::Vacant { next_free } => Some(next_free),
    }
}

closed spec fn slot_links<T>(slots: Seq<Slot<T>>) -> Seq<Option<usize>> {
    slots.map_values(|slot: Slot<T>| slot_link(slot))
}

proof fn preserve_shape<T>(before: Seq<Slot<T>>, after: Seq<Slot<T>>, free: Seq<usize>, size: usize, head: usize)
    requires coherent(before, free, size, head), before.len() <= usize::MAX, slot_links(after) == slot_links(before),
    ensures coherent(after, free, size, head),
{
    reveal(slot_links);
    assert(slot_links(after).len() == after.len());
    assert(slot_links(before).len() == before.len());
    assert(after.len() == before.len());
    assert forall|i: int| 0 <= i < after.len() implies
        slot_link(#[trigger] after[i]) == slot_link(before[i]) by {
        assert(slot_links(after)[i] == slot_links(before)[i]);
    }
    assert forall|i: int| 0 <= i < free.len() implies {
        let slot = #[trigger] free[i];
        slot < after.len() && after[slot as int] == Slot::<T>::Vacant { next_free: next_free(free, i) }
    } by {
        let slot = free[i];
        assert(before[slot as int] == Slot::<T>::Vacant { next_free: next_free(free, i) });
        assert(slot_link(after[slot as int]) == Some(next_free(free, i)));
    }
    assert forall|i: int| 0 <= i < after.len() && (#[trigger] after[i]) is Vacant
        implies free.contains(i as usize) by {
        assert(slot_link(before[i]).is_some());
        assert(before[i] is Vacant);
    }
}

impl<T> Slab<T> {
    /// Iterates over `(index, &mut T)` for every occupied slot in increasing index order.
    pub fn iter_mut(&mut self) -> (iter: SlabIterMut<'_, T>)
        requires old(self).well_formed(),
        ensures
            iter.items() == old(self).entries_in_slot_order(),
            iter.current_values() == old(self).slots_model(),
            iter.keeps_slot_links() ==> final(self).well_formed(),
            iter.reported_len() == old(self).size(),
            iter.items().len() == iter.reported_len(),
            iter.slot_index() == 0,
            final(self).slots_model() == iter.future_values(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            final(self).size() == old(self).size(),
            final(self).vacancy_order() == old(self).vacancy_order(),
    {
        let remaining = self.len;
        let _len = self.slots.len();
        let ghost free = self.vacancy_order();
        let ghost head = self.free_head;
        proof {
            self.slot_entries_model();
            coherent_occupied_count(self.slots@, self.vacancy_order(), self.size(), self.free_head);
        }
        let slots = vec_as_mut_slice(&mut self.slots);
        let iter = SlabIterMut { slots: Some(slots), index: 0, remaining };
        proof {
            if iter.keeps_slot_links() {
                preserve_shape(iter.slots_now(), iter.slots_later(), free, remaining, head);
            }
        }
        iter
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

    #[verifier::prophetic]
    pub closed spec fn keeps_slot_links(&self) -> bool {
        slot_links(self.slots_later()) == slot_links(self.slots_now())
    }

    /// Confirms that the resolved iterator left its remaining slots intact.
    pub proof fn confirm_slot_links(self)
        requires has_resolved(self),
        ensures self.keeps_slot_links(), self.future_values() == self.current_values(),
    {
        match self.slots {
            Some(slots) => { assert(has_resolved(slots)); }
            None => {}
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
            final(self).keeps_slot_links() == old(self).keeps_slot_links(),
            match item {
                Some((index, value)) => {
                    let offset = index as int - old(self).slot_index() as int;
                    &&& 0 <= offset < old(self).current_values().len()
                    &&& (index, *value) == old(self).items()[0]
                    &&& old(self).current_values()[offset] == Some(*value)
                    &&& forall|i: int| 0 <= i < offset ==>
                        (#[trigger] old(self).current_values()[i]).is_none()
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
                forall|i: int| 0 <= i < index as int - first as int ==> (#[trigger] original_slots[i]) is Vacant,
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
                        assert forall|i: int| 0 <= i < offset implies
                            (#[trigger] old(self).current_values()[i]).is_none() by {
                            assert(original_slots[i] is Vacant);
                        }
                        assert(self.slots_later() == tail_future);
                        let links = slot_links(original_slots).take(offset + 1);
                        assert(slot_links(future) =~= links + slot_links(tail_future));
                        assert(slot_links(original_slots) =~= links + slot_links(self.slots_now()));
                        assert((links + slot_links(tail_future)).skip(links.len() as int) =~= slot_links(tail_future));
                        assert((links + slot_links(self.slots_now())).skip(links.len() as int) =~= slot_links(self.slots_now()));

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
                        assert(original_slots[offset] is Vacant);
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
