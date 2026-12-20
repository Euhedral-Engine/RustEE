// verus: proven
//! Dense slot table with an intrusive `O(1)` free list and stable `usize` indices.

use std::collections::TryReserveError;
use std::mem::replace;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::index_pool::room_to_release;
#[cfg(verus_keep_ghost)]
use super::verus::slab::{coherent, inserted, removed};
use std_glue::vec_capacity;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vec::axiom_spec_len;

mod iterators;
mod std_glue;

pub use iterators::{SlabDrain, SlabIter, SlabIterMut};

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
/// a second backing allocation. Once the slab reaches its high-water mark (or is preallocated with
/// [`with_capacity`](Self::with_capacity)), steady-state inserts and removes perform zero heap
/// allocations.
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
#[derive(Clone)]
pub struct Slab<T> {
    slots: Vec<Slot<T>>,
    free_head: usize,
    len: usize,
    vacancies: Ghost<Seq<usize>>,
}

impl<T> Default for Slab<T> {
    fn default() -> Self {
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

    pub closed spec fn size(&self) -> usize {
        self.len
    }

    pub closed spec fn next_slot(&self) -> usize {
        if self.free_head == NONE { self.slots@.len() as usize } else { self.free_head }
    }

    pub closed spec fn well_formed(&self) -> bool {
        coherent(self.slots@, self.vacancies@, self.len, self.free_head)
    }

    // Synchronizes the erased free-list model for the runtime iterator implementation.
    fn clear_vacant_slots(&mut self)
        ensures
            final(self).vacancy_order().len() == 0,
            final(self).slots@ == old(self).slots@,
            final(self).len == old(self).len,
            final(self).free_head == old(self).free_head,
    {
        self.vacancies = Ghost(Seq::empty());
    }

    /// Creates an empty slab without preallocating.
    pub fn new() -> (slab: Self)
        ensures slab.well_formed(), slab.slots_model().len() == 0, slab.size() == 0,
    {
        Self {
            slots: Vec::new(),
            free_head: NONE,
            len: 0,
            vacancies: Ghost(Seq::empty()),
        }
    }

    /// Creates an empty slab with capacity for at least `capacity` slots without reallocating.
    pub fn with_capacity(capacity: usize) -> (slab: Self)
        ensures slab.well_formed(), slab.slots_model().len() == 0, slab.size() == 0,
    {
        Self {
            slots: Vec::with_capacity(capacity),
            free_head: NONE,
            len: 0,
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

    /// Returns the total number of slots the backing vector can hold without reallocating.
    #[inline]
    pub fn capacity(&self) -> (capacity: usize)
        ensures capacity >= self.slots_model().len(),
    {
        vec_capacity(&self.slots)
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
    {
        let vacant = self.slots.len() - self.len;
        if additional <= vacant {
            return Ok(());
        }
        let result = self.slots.try_reserve(additional - vacant);
        proof {
            assert(self.slots@ == old(self).slots@);
        }
        result
    }

    /// Returns the slot index that the next [`insert`](Self::insert) will assign.
    #[inline]
    pub fn next_index(&self) -> (index: usize)
        ensures index == self.next_slot(),
    {
        if self.free_head != NONE {
            self.free_head
        } else {
            self.slots.len()
        }
    }

    /// Inserts `value` into a vacant slot (or appends a new slot) and returns its stable index.
    #[inline]
    pub fn insert(&mut self, value: T) -> (index: usize)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).size() == old(self).size() + 1,
            index == old(self).next_slot(),
            if index == old(self).slots_model().len() {
                final(self).slots_model() == old(self).slots_model().push(Some(value))
            } else {
                final(self).slots_model() == old(self).slots_model().update(index as int, Some(value))
            },
    {
        let index = self.next_index();
        self.insert_at_next(index, value);
        index
    }

    /// Constructs a value knowing the slot index it will occupy and inserts it.
    ///
    /// If `f` panics, the slab is left unchanged.
    #[inline]
    pub fn insert_with<F>(&mut self, f: F) -> (index: usize)
        where F: FnOnce(usize) -> T,
        requires
            old(self).well_formed(),
            call_requires(f, (old(self).next_slot(),)),
        ensures
            final(self).well_formed(),
            final(self).size() == old(self).size() + 1,
            index == old(self).next_slot(),
            call_ensures(f, (index,), final(self).slots_model()[index as int].unwrap()),
            if index == old(self).slots_model().len() {
                final(self).slots_model() == old(self).slots_model().push(final(self).slots_model()[index as int])
            } else {
                final(self).slots_model() == old(self).slots_model().update(
                    index as int, final(self).slots_model()[index as int])
            },
    {
        let index = self.next_index();
        let value = f(index);
        self.insert_at_next(index, value);
        index
    }

    #[inline]
    fn insert_at_next(&mut self, index: usize, value: T)
        requires old(self).well_formed(), index == old(self).next_slot(),
        ensures
            final(self).well_formed(),
            final(self).size() == old(self).size() + 1,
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
            let previous = replace(&mut self.slots[index], Slot::Occupied(value));
            match previous {
                Slot::Vacant { next_free } => self.free_head = next_free,
                Slot::Occupied(_) => unreachable!("free list pointed to an occupied slot"),
            }
            self.vacancies = Ghost(vacancies.skip(1));
        } else {
            self.slots.push(Slot::Occupied(value));
        }
        proof {
            axiom_spec_len(&self.slots);
            assert(len < usize::MAX);
        }
        self.len += 1;
        proof {
            inserted(before, vacancies, len, head, value);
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
            match value {
                Some(item) => index < old(self).slots_model().len()
                    && old(self).slots_model()[index as int] == Some(item)
                    && final(self).slots_model() == old(self).slots_model().update(index as int, None)
                    && final(self).size() + 1 == old(self).size(),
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
        let slot = &mut self.slots[index];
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
            match value {
                Some(item) => index < old(self).slots_model().len()
                    && old(self).slots_model()[index as int] == Some(*item)
                    && final(self).slots_model() =~= old(self).slots_model().update(index as int, Some(*final(item))),
                None => final(self).slots_model() == old(self).slots_model()
                    && final(self).vacancy_order() == old(self).vacancy_order()
                    && final(self).size() == old(self).size(),
            },
    {
        if index >= self.slots.len() {
            return None;
        }
        match &mut self.slots[index] {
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
        ensures final(self).well_formed(), final(self).slots_model().len() == 0, final(self).size() == 0,
    {
        self.free_head = NONE;
        self.len = 0;
        self.clear_vacant_slots();
        self.slots.clear();
    }

}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/collections/slab.rs"]
mod tests;
