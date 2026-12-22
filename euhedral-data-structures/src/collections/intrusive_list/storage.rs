// verus: proven
use vstd::prelude::*;

use super::{LinkProjection, ListLink};
use crate::collections::{Slab, vec_support::vec_as_mut_slice};

verus! {

/// Indexed storage whose elements can be reached by dense `usize` slot index.
///
/// Implemented for [`Slab<T>`](Slab), `[T]`, and `Vec<T>`.
///
/// During a list operation, each slot must consistently identify the same item and distinct
/// occupied slots must identify distinct items. A mutable borrow writes back to that slot, leaving
/// other slots and the set of occupied indices unchanged.
///
/// A list's link accessor must return normally, consistently select the same link in each item,
/// and leave the item unchanged apart from writes through the returned borrow.
pub trait SlotStore {
    /// Element type stored in each slot.
    type Item;

    /// Slots in index order, including vacancies.
    spec fn slots(&self) -> Seq<Option<Self::Item>>;

    /// Storage whose slots support repeatable exclusive borrowing.
    spec fn valid_slots(&self) -> bool;

    /// Returns a reference to the element at `index`, or `None` if vacant or out of bounds.
    fn get_slot(&self, index: usize) -> (value: Option<&Self::Item>)
        ensures
            match value {
                Some(item) => index < self.slots().len() && self.slots()[index as int] == Some(*item),
                None => index >= self.slots().len() || self.slots()[index as int] is None,
            },
    ;

    /// Returns a mutable reference to the element at `index`, or `None` if vacant or out of bounds.
    fn get_slot_mut(&mut self, index: usize) -> (value: Option<&mut Self::Item>)
        requires old(self).valid_slots(),
        ensures
            final(self).valid_slots(),
            match value {
                Some(item) => index < old(self).slots().len()
                    && old(self).slots()[index as int] == Some(*item)
                    && final(self).slots() == old(self).slots().update(index as int, Some(*final(item))),
                None => (index >= old(self).slots().len() || old(self).slots()[index as int] is None)
                    && final(self).slots() == old(self).slots(),
            },
    ;
}

impl<T> SlotStore for Slab<T> {
    type Item = T;

    open spec fn slots(&self) -> Seq<Option<T>> {
        self.slots_model()
    }

    open spec fn valid_slots(&self) -> bool {
        self.well_formed()
    }

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        self.get_mut(index)
    }
}

impl<T> SlotStore for [T] {
    type Item = T;

    open spec fn slots(&self) -> Seq<Option<T>> {
        self@.map_values(|item: T| Some(item))
    }

    open spec fn valid_slots(&self) -> bool { true }

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        let ghost before = self@;
        match self.get_mut(index) {
            Some(item) => {
                proof {
                    let updated = before.update(index as int, *final(item));
                    assert(updated.map_values(|value: T| Some(value)) =~=
                        before.map_values(|value: T| Some(value)).update(index as int, Some(*final(item))));
                }
                Some(item)
            },
            None => None,
        }
    }
}

impl<T> SlotStore for Vec<T> {
    type Item = T;

    open spec fn slots(&self) -> Seq<Option<T>> {
        self@.map_values(|item: T| Some(item))
    }

    open spec fn valid_slots(&self) -> bool { true }

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.as_slice().get_slot(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        vec_as_mut_slice(self).get_slot_mut(index)
    }
}

#[inline]
pub(super) fn selected_link<'a, S, F>(
    store: &'a mut S,
    index: usize,
    select: &mut F,
    Ghost(projection): Ghost<LinkProjection<S::Item>>,
) -> (result: Option<&'a mut ListLink>)
where
    S: SlotStore + ?Sized,
    F: FnMut(&mut S::Item) -> &mut ListLink,
    requires old(store).valid_slots(), projection.selects(*old(select)),
    ensures
        final(store).valid_slots(),
        projection.selects(*final(select)),
        match result {
            Some(link) => projection.at(old(store).slots(), index) == Some(*link)
                && index < old(store).slots().len()
                && old(store).slots()[index as int] is Some
                && final(store).slots() == projection.set(old(store).slots(), index, *final(link)),
            None => projection.at(old(store).slots(), index) is None
                && final(store).slots() == old(store).slots(),
        },
{
    proof { reveal(LinkProjection::selects); }
    let item = store.get_slot_mut(index)?;
    Some(select(item))
}

} // verus!
