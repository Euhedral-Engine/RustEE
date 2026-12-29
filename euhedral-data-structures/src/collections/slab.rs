// verus: proven
//! Dense slot table with an intrusive `O(1)` free list and stable `usize` indices.

use std::collections::TryReserveError;
use std::mem::replace;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::vec_support::allocated_capacity;
use super::vec_support::{
    vec_clear, vec_get_mut, vec_push_reserved, vec_try_reserve, vec_with_capacity,
};
#[cfg(verus_keep_ghost)]
use super::verus::index_pool::room_to_release;
#[cfg(verus_keep_ghost)]
use super::verus::slab::{coherent, inserted, removed};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vec::axiom_spec_len;

mod debug;
mod drain;
mod iter;
mod iter_mut;

pub use drain::SlabDrain;
pub use iter::SlabIter;
pub use iter_mut::SlabIterMut;

verus! {

/// Sentinel marking the end of the intrusive vacant-slot free list.
pub(super) const NONE: usize = usize::MAX;

#[derive(Clone, Debug)]
pub(super) enum Slot<T> {
    Occupied(T),
    Vacant { next_free: usize },
}

/// A dense slot table storing values `T` at stable `usize` indices with `O(1)` insert, remove,
/// and indexed access.
///
/// Vacant slots form an intrusive LIFO free list stored inside the `Slot<T>` enum itself, avoiding
/// a second backing allocation. Inserting and removing never allocate. Allocate slots with
/// [`with_capacity`](Self::with_capacity) or add them with [`reserve`](Self::reserve).
///
/// # Complexity
///
/// - [`insert`](Self::insert), [`insert_with`](Self::insert_with), [`remove`](Self::remove),
///   [`get`](Self::get), [`get_mut`](Self::get_mut), [`contains`](Self::contains),
///   [`len`](Self::len), [`is_empty`](Self::is_empty): `O(1)`.
/// - [`iter`](Self::iter), [`iter_mut`](Self::iter_mut), [`drain`](Self::drain),
///   [`clear`](Self::clear): `O(high_water)`.
///
/// Plain single-owner structure: all mutations require `&mut self`.
pub struct Slab<T> {
    slots: Vec<Slot<T>>,
    free_head: usize,
    len: usize,
    capacity: usize,
    vacancies: Ghost<Seq<usize>>,
}

impl<T: Clone> Clone for Slab<T> {
    fn clone(&self) -> (copy: Self)
        ensures
            self.well_formed() ==> copy.well_formed(),
            copy.reserved_slots() == self.reserved_slots(),
            copy.size() == self.size(),
            copy.vacancy_order() == self.vacancy_order(),
            copy.slots_model().len() == self.slots_model().len(),
            forall|i: int| 0 <= i < self.slots_model().len() ==> {
                let original = #[trigger] self.slots_model()[i];
                let copied = copy.slots_model()[i];
                match original {
                    Some(value) => copied matches Some(clone) && cloned(value, clone),
                    None => copied is None,
                }
            },
    {
        let len = self.slots.len();
        let capacity = self.capacity.max(len);
        let mut slots = vec_with_capacity(capacity);
        let mut index = 0;
        while index < len
            invariant
                index == slots@.len(),
                len == self.slots@.len(),
                index <= len <= capacity <= allocated_capacity(slots),
                forall|i: int| 0 <= i < index ==> {
                    let copied = #[trigger] slots@[i];
                    match self.slots@[i] {
                        Slot::Vacant { next_free } => copied == Slot::<T>::Vacant { next_free },
                        Slot::Occupied(value) => copied matches Slot::Occupied(clone) && cloned(value, clone),
                    }
                },
            decreases len - index,
        {
            let slot = match &self.slots[index] {
                Slot::Vacant { next_free } => Slot::Vacant { next_free: *next_free },
                Slot::Occupied(value) => Slot::Occupied(value.clone()),
            };
            vec_push_reserved(&mut slots, slot);
            index += 1;
        }
        let copy = Self {
            slots,
            free_head: self.free_head,
            len: self.len,
            capacity: self.capacity,
            vacancies: self.vacancies,
        };
        proof {
            assert forall|i: int| 0 <= i < self.slots_model().len() implies {
                let original = #[trigger] self.slots_model()[i];
                let copied = copy.slots_model()[i];
                match original {
                    Some(value) => copied matches Some(clone) && cloned(value, clone),
                    None => copied is None,
                }
            } by {
                let _slot = copy.slots@[i];
            }
            if self.well_formed() {
                let free = self.vacancies@;
                assert forall|i: int| 0 <= i < free.len() implies {
                    let slot = #[trigger] free[i];
                    slot < copy.slots@.len()
                        && copy.slots@[slot as int] == Slot::<T>::Vacant { next_free: super::verus::slab::next_free(free, i) }
                } by {
                    assert(copy.slots@[free[i] as int] == self.slots@[free[i] as int]);
                }
                assert forall|i: int| 0 <= i < copy.slots@.len() && (#[trigger] copy.slots@[i]) is Vacant
                    implies free.contains(i as usize) by {
                    assert(self.slots@[i] is Vacant);
                }
            }
        }
        copy
    }
}

impl<T> Default for Slab<T> {
    fn default() -> (slab: Self)
        ensures
            slab.well_formed(),
            slab.slots_model().len() == 0,
            slab.size() == 0,
            slab.vacancy_order().len() == 0,
            slab.reserved_slots() == 0,
    {
        Self::new()
    }
}

impl<T> Slab<T> {
    pub closed spec fn slots_model(&self) -> Seq<Option<T>> {
        self.slots@.map_values(|slot: Slot<T>| match slot {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        })
    }

    pub closed spec fn vacancy_order(&self) -> Seq<usize> {
        self.vacancies@
    }

    pub open spec fn vacancy_after_insert(&self) -> Seq<usize> {
        if self.vacancy_order().len() == 0 {
            self.vacancy_order()
        } else {
            self.vacancy_order().skip(1)
        }
    }

    pub closed spec fn size(&self) -> usize {
        self.len
    }

    pub open spec fn next_slot(&self) -> usize {
        if self.vacancy_order().len() == 0 {
            self.slots_model().len() as usize
        } else {
            self.vacancy_order()[0]
        }
    }

    pub closed spec fn reserved_slots(&self) -> usize {
        self.capacity
    }

    pub open spec fn has_insert_room(&self) -> bool {
        self.size() < self.reserved_slots()
    }

    pub closed spec fn well_formed(&self) -> bool {
        &&& coherent(self.slots@, self.vacancies@, self.len, self.free_head)
        &&& self.slots@.len() <= self.capacity <= allocated_capacity(self.slots)
    }

    // Synchronizes the erased free-list model for the runtime iterator implementation.
    fn clear_vacant_slots(&mut self)
        ensures
            final(self).vacancy_order().len() == 0,
            final(self).slots == old(self).slots,
            final(self).len == old(self).len,
            final(self).free_head == old(self).free_head,
            final(self).reserved_slots() == old(self).reserved_slots(),
    {
        self.vacancies = Ghost(Seq::empty());
    }

    /// Creates an empty slab. Call [`reserve`](Self::reserve) before inserting.
    pub fn new() -> (slab: Self)
        ensures
            slab.well_formed(), slab.slots_model().len() == 0, slab.size() == 0, slab.vacancy_order().len() == 0,
            slab.reserved_slots() == 0,
    {
        Self {
            slots: Vec::new(),
            free_head: NONE,
            len: 0,
            capacity: 0,
            vacancies: Ghost(Seq::empty()),
        }
    }

    /// Creates an empty slab with exactly `capacity` slots available for insertion.
    pub fn with_capacity(capacity: usize) -> (slab: Self)
        ensures
            slab.well_formed(), slab.slots_model().len() == 0, slab.size() == 0, slab.vacancy_order().len() == 0,
            slab.reserved_slots() == capacity,
    {
        Self {
            slots: vec_with_capacity(capacity),
            free_head: NONE,
            len: 0,
            capacity,
            vacancies: Ghost(Seq::empty()),
        }
    }

    /// Returns the number of currently occupied slots.
    #[inline]
    pub fn len(&self) -> (len: usize)
        ensures len == self.size(),
    {
        self.len
    }

    /// Returns `true` if no slots are occupied.
    #[inline]
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.size() == 0),
    {
        self.len == 0
    }

    /// Returns the total number of occupied and available slots.
    #[inline]
    pub fn capacity(&self) -> (capacity: usize)
        ensures capacity == self.reserved_slots(),
    {
        self.capacity
    }

    /// Reserves capacity for at least `additional` more elements to be inserted without
    /// reallocating, taking already-vacant slots in the free list into account.
    ///
    /// Returns an error without changing the slab if the requested capacity cannot be reserved.
    pub fn reserve(&mut self, additional: usize) -> (result: Result<(), TryReserveError>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).slots_model() == old(self).slots_model(),
            final(self).size() == old(self).size(),
            final(self).vacancy_order() == old(self).vacancy_order(),
            final(self).reserved_slots() >= old(self).reserved_slots(),
            old(self).size() + additional <= old(self).reserved_slots() ==> result.is_ok(),
            result.is_ok() ==> final(self).reserved_slots()
                == if old(self).reserved_slots() >= old(self).size() + additional {
                    old(self).reserved_slots()
                } else {
                    (old(self).size() + additional) as usize
                },
            result.is_err() ==> final(self).reserved_slots() == old(self).reserved_slots(),
    {
        if additional <= self.capacity() - self.len {
            return Ok(());
        }
        let vacant = self.slots.len() - self.len;
        let result = vec_try_reserve(&mut self.slots, additional - vacant);
        if result.is_ok() {
            self.capacity = self.len + additional;
        }
        result
    }

    /// Returns the slot index that the next successful [`insert`](Self::insert) will assign.
    #[inline]
    pub fn next_index(&self) -> (index: usize)
        requires self.well_formed(),
        ensures index == self.next_slot(),
    {
        if self.free_head != NONE {
            self.free_head
        } else {
            self.slots.len()
        }
    }

    #[inline]
    fn can_insert(&self) -> (room: bool)
        requires self.well_formed(),
        ensures room == self.has_insert_room(),
    {
        self.len < self.capacity
    }

    /// Inserts `value` into a vacant or reserved slot and returns its stable index.
    ///
    /// Returns `Err(value)` unchanged if all reserved slots are occupied.
    #[inline]
    pub fn insert(&mut self, value: T) -> (result: Result<usize, T>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            result.is_ok() == old(self).has_insert_room(),
            match result {
                Ok(index) => final(self).size() == old(self).size() + 1
                    && final(self).vacancy_order() == old(self).vacancy_after_insert()
                    && index == old(self).next_slot()
                    && index <= old(self).slots_model().len()
                    && (index < old(self).slots_model().len() ==> old(self).slots_model()[index as int] is None)
                    && final(self).slots_model() == if index == old(self).slots_model().len() {
                        old(self).slots_model().push(Some(value))
                    } else {
                        old(self).slots_model().update(index as int, Some(value))
                    },
                Err(refused) => refused == value && *final(self) == *old(self),
            },
    {
        if !self.can_insert() {
            return Err(value);
        }
        let index = self.next_index();
        self.insert_at_next(index, value);
        Ok(index)
    }

    /// Constructs a value knowing the slot index it will occupy and inserts it.
    ///
    /// Returns the uncalled closure if all reserved slots are occupied. If `f` panics,
    /// the slab is left unchanged.
    #[inline]
    pub fn insert_with<F>(&mut self, f: F) -> (result: Result<usize, F>)
        where F: FnOnce(usize) -> T,
        requires
            old(self).well_formed(),
            old(self).has_insert_room() ==> call_requires(f, (old(self).next_slot(),)),
        ensures
            final(self).well_formed(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            result.is_ok() == old(self).has_insert_room(),
            match result {
                Ok(index) => final(self).size() == old(self).size() + 1
                    && final(self).vacancy_order() == old(self).vacancy_after_insert()
                    && index == old(self).next_slot()
                    && index <= old(self).slots_model().len()
                    && (index < old(self).slots_model().len() ==> old(self).slots_model()[index as int] is None)
                    && call_ensures(f, (index,), final(self).slots_model()[index as int].unwrap())
                    && final(self).slots_model() == if index == old(self).slots_model().len() {
                        old(self).slots_model().push(final(self).slots_model()[index as int])
                    } else {
                        old(self).slots_model().update(index as int, final(self).slots_model()[index as int])
                    },
                Err(refused) => refused == f && *final(self) == *old(self),
            },
    {
        if !self.can_insert() {
            return Err(f);
        }
        let index = self.next_index();
        let value = f(index);
        self.insert_at_next(index, value);
        Ok(index)
    }

    #[inline]
    fn insert_at_next(&mut self, index: usize, value: T)
        requires old(self).well_formed(), old(self).has_insert_room(), index == old(self).next_slot(),
        ensures
            index <= old(self).slots_model().len(),
            index < old(self).slots_model().len() ==> old(self).slots_model()[index as int] is None,
            final(self).well_formed(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            final(self).size() == old(self).size() + 1,
            final(self).vacancy_order() == old(self).vacancy_after_insert(),
            if index == old(self).slots_model().len() {
                final(self).slots_model() == old(self).slots_model().push(Some(value))
            } else {
                final(self).slots_model() == old(self).slots_model().update(index as int, Some(value))
            },
    {
        let ghost vacancies = self.vacancies@;
        let ghost head = self.free_head;
        let ghost before = self.slots@;
        let ghost len = self.len;
        proof {
            axiom_spec_len(&self.slots);
            assert(before.len() <= usize::MAX);
        }
        if self.free_head != NONE {
            proof {
                assert(vacancies.len() > 0);
                assert(before[index as int] is Vacant);
            }
            let previous = replace(vec_get_mut(&mut self.slots, index), Slot::Occupied(value));
            match previous {
                Slot::Vacant { next_free } => self.free_head = next_free,
                Slot::Occupied(_) => unreachable!("free list pointed to an occupied slot"),
            }
            self.vacancies = Ghost(vacancies.skip(1));
        } else {
            vec_push_reserved(&mut self.slots, Slot::Occupied(value));
        }
        proof {
            axiom_spec_len(&self.slots);
            assert(len < usize::MAX);
        }
        self.len += 1;
        proof {
            inserted(before, vacancies, len, head, value);
            assert(old(self).slots_model().len() == before.len());
            if head != NONE {
                assert(index < before.len());
                assert(old(self).slots_model()[index as int] is None);
            }
            if head == NONE {
                assert(self.slots_model() =~= old(self).slots_model().push(Some(value)));
            } else {
                assert(self.slots_model() =~= old(self).slots_model().update(index as int, Some(value)));
            }
        }
    }

    /// Removes and returns the value at `index`, or `None` if `index` is out of bounds or vacant.
    #[inline]
    pub fn remove(&mut self, index: usize) -> (value: Option<T>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).slots_model().len() == old(self).slots_model().len(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            value.is_some() == (index < old(self).slots_model().len()
                && old(self).slots_model()[index as int] is Some),
            match value {
                Some(item) => index < old(self).slots_model().len()
                    && old(self).slots_model()[index as int] == Some(item)
                    && final(self).slots_model() == old(self).slots_model().update(index as int, None)
                    && final(self).size() + 1 == old(self).size()
                    && final(self).vacancy_order() == seq![index] + old(self).vacancy_order(),
                None => final(self).slots_model() == old(self).slots_model()
                    && final(self).vacancy_order() == old(self).vacancy_order()
                    && final(self).size() == old(self).size(),
            },
    {
        let ghost prior = self.slots@;
        let ghost vacancies = self.vacancies@;
        let ghost head = self.free_head;
        let ghost len = self.len;
        let count = self.slots.len();
        if index >= count {
            return None;
        }
        let slot = vec_get_mut(&mut self.slots, index);
        if matches!(slot, Slot::Vacant { .. }) {
            return None;
        }
        proof {
            assert(!vacancies.contains(index)) by {
                if vacancies.contains(index) {
                    let i = choose|i: int| 0 <= i < vacancies.len() && vacancies[i] == index;
                    assert(prior[vacancies[i] as int] is Vacant);
                }
            }
            room_to_release(vacancies, count, index);
        }
        let previous = replace(
            slot,
            Slot::Vacant {
                next_free: self.free_head,
            },
        );
        self.free_head = index;
        self.len -= 1;
        self.vacancies = Ghost(seq![index] + vacancies);
        proof {
            removed(prior, vacancies, len, head, index);
            assert(self.slots_model() =~= old(self).slots_model().update(index as int, None));
        }
        match previous {
            Slot::Occupied(value) => Some(value),
            _vacant => None,
        }
    }

    /// Returns a reference to the value at `index`, or `None` if out of bounds or vacant.
    #[inline]
    pub fn get(&self, index: usize) -> (value: Option<&T>)
        ensures
            match value {
                Some(item) => index < self.slots_model().len() && self.slots_model()[index as int] == Some(*item),
                None => index >= self.slots_model().len() || self.slots_model()[index as int] is None,
            },
    {
        match self.slots.as_slice().get(index)? {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        }
    }

    /// Returns a mutable reference to the value at `index`, or `None` if out of bounds or vacant.
    #[inline]
    pub fn get_mut(&mut self, index: usize) -> (value: Option<&mut T>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).size() == old(self).size(),
            final(self).reserved_slots() == old(self).reserved_slots(),
            final(self).vacancy_order() == old(self).vacancy_order(),
            value.is_some() == (index < old(self).slots_model().len()
                && old(self).slots_model()[index as int] is Some),
            match value {
                Some(item) => index < old(self).slots_model().len()
                    && old(self).slots_model()[index as int] == Some(*item)
                    && final(self).slots_model() =~= old(self).slots_model().update(index as int, Some(*final(item))),
                None => final(self).slots_model() == old(self).slots_model(),
            },
    {
        if index >= self.slots.len() {
            return None;
        }
        match vec_get_mut(&mut self.slots, index) {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        }
    }

    /// Returns `true` if `index` refers to an occupied slot.
    #[inline]
    pub fn contains(&self, index: usize) -> (present: bool)
        ensures present == (index < self.slots_model().len() && self.slots_model()[index as int] is Some),
    {
        self.get(index).is_some()
    }

    /// Drops all occupied values and resets the slab to empty while keeping its allocated
    /// capacity.
    pub fn clear(&mut self)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).slots_model().len() == 0,
            final(self).size() == 0,
            final(self).reserved_slots() == old(self).reserved_slots(),
    {
        self.free_head = NONE;
        self.len = 0;
        self.clear_vacant_slots();
        vec_clear(&mut self.slots);
    }

}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/collections/slab.rs"]
mod tests;
