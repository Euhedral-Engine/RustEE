//! Intrusive index-based doubly-linked list operating over a [`Slab`] or slice.

use std::mem::swap;
use std::sync::Arc;

use super::Slab;

/// Sentinel stored in [`ListLink`] when a node is not linked into any list.
const UNLINKED: usize = usize::MAX;
/// Sentinel marking the absent predecessor of a list head or successor of a list tail.
const NONE: usize = usize::MAX - 1;
#[derive(Clone, Debug)]
struct ListIdentity(Arc<()>);

impl PartialEq for ListIdentity {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for ListIdentity {}

/// Indexed storage whose elements can be reached by dense `usize` slot index.
///
/// Implemented for [`Slab<T>`](super::Slab), `[T]`, and `Vec<T>`.
///
/// During a list operation, each slot must consistently identify the same item and distinct
/// occupied slots must identify distinct items. A list's link accessor must consistently select
/// the same link in each item and leave its ownership and neighbors unchanged.
pub trait SlotStore {
    /// Element type stored in each slot.
    type Item;

    /// Returns a reference to the element at `index`, or `None` if vacant or out of bounds.
    fn get_slot(&self, index: usize) -> Option<&Self::Item>;

    /// Returns a mutable reference to the element at `index`, or `None` if vacant or out of bounds.
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut Self::Item>;
}

impl<T> SlotStore for Slab<T> {
    type Item = T;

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

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        self.get_mut(index)
    }
}

impl<T> SlotStore for Vec<T> {
    type Item = T;

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.as_slice().get(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        self.as_mut_slice().get_mut(index)
    }
}

/// Intrusive doubly-linked list pointers embedded inside a node stored in a [`SlotStore`].
///
/// A struct may contain multiple `ListLink` fields to participate in independent lists over the
/// same storage (selected by the accessor closure passed to [`ListHead`] methods).
///
/// `ListLink` is intentionally neither `Copy` nor `Clone` so linked pointers cannot be duplicated
/// accidentally across slots.
#[derive(Debug, PartialEq, Eq)]
pub struct ListLink {
    prev: usize,
    next: usize,
    owner: Option<ListIdentity>,
}

impl Default for ListLink {
    fn default() -> Self {
        Self::new()
    }
}

impl ListLink {
    /// Creates an unlinked `ListLink`.
    pub const fn new() -> Self {
        Self {
            prev: UNLINKED,
            next: UNLINKED,
            owner: None,
        }
    }

    /// Returns `true` if this link is currently part of a list.
    #[inline]
    pub const fn is_linked(&self) -> bool {
        self.owner.is_some()
    }

    /// Returns the slot index of the predecessor node, or `None` if unlinked or at the head.
    #[inline]
    pub const fn prev(&self) -> Option<usize> {
        if self.prev >= NONE {
            None
        } else {
            Some(self.prev)
        }
    }

    /// Returns the slot index of the successor node, or `None` if unlinked or at the tail.
    #[inline]
    pub const fn next(&self) -> Option<usize> {
        if self.next >= NONE {
            None
        } else {
            Some(self.next)
        }
    }

    #[inline]
    fn detach(&mut self) -> Option<ListIdentity> {
        self.prev = UNLINKED;
        self.next = UNLINKED;
        self.owner.take()
    }
}

/// Head of an intrusive doubly-linked list whose nodes live in a [`SlotStore`] (such as a
/// [`Slab`] or slice).
///
/// Multiple independent `ListHead`s may share one backing storage (for example, a ready queue and
/// per-resource waiter lists over a single `Slab<Op>`). Push, pop, unlink, and LRU move operations
/// run in `O(1)` time; [`clear`](Self::clear) runs in `O(len)` time; [`append`](Self::append) runs
/// in `O(1)` time when either list is empty and `O(other.len())` time when both are non-empty to
/// transfer node ownership. Construction allocates the ownership identity. List operations reuse it.
///
/// # Structural invariant checks
///
/// - Each `ListHead` has a distinct identity. Each linked node holds its identity until unlinked,
///   relabeled by [`append`](Self::append), or dropped. A retained link keeps that identity live
///   after its head is dropped.
/// - [`push_back`](Self::push_back) and [`push_front`](Self::push_front) return `false` without
///   modifying the list if `slot` is out of bounds, vacant, already linked, or collides with an
///   internal sentinel (`>= usize::MAX - 1`).
/// - [`unlink`](Self::unlink), [`move_to_back`](Self::move_to_back), and
///   [`move_to_front`](Self::move_to_front) return `false` without modifying anything if the list
///   is empty, `slot` is absent or unlinked, `slot` belongs to a different list (including
///   interior nodes), or its boundary/neighbor links disagree with this list.
/// - `ListHead` is intentionally neither `Copy` nor `Clone` so two heads cannot alias the same
///   linked nodes.
///
/// Plain single-owner structure: all mutations require `&mut self`.
#[derive(Debug, PartialEq, Eq)]
pub struct ListHead {
    head: usize,
    tail: usize,
    len: usize,
    id: ListIdentity,
}

impl Default for ListHead {
    fn default() -> Self {
        Self::new()
    }
}

impl ListHead {
    /// Creates an empty list head with its own identity.
    pub fn new() -> Self {
        Self {
            head: NONE,
            tail: NONE,
            len: 0,
            id: ListIdentity(Arc::new(())),
        }
    }

    /// Returns the slot index at the front of the list, or `None` if empty.
    #[inline]
    pub const fn front(&self) -> Option<usize> {
        if self.head == NONE {
            None
        } else {
            Some(self.head)
        }
    }

    /// Returns the slot index at the back of the list, or `None` if empty.
    #[inline]
    pub const fn back(&self) -> Option<usize> {
        if self.tail == NONE {
            None
        } else {
            Some(self.tail)
        }
    }

    /// Returns the number of linked nodes.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the list contains no nodes.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Appends `slot` to the back of the list.
    ///
    /// Returns `true` if inserted, or `false` without mutating the list if `slot` is absent,
    /// already linked, out of the valid index range (`< usize::MAX - 1`), or the current
    /// tail does not match `store`.
    #[inline]
    pub fn push_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        self.link_back(store, slot, None, link)
    }

    #[inline]
    fn link_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        owner: Option<ListIdentity>,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if slot >= NONE {
            return false;
        }
        let Some(node) = store.get_slot_mut(slot) else {
            return false;
        };
        let node_link = link(node);
        if node_link.is_linked() {
            return false;
        }
        let old_tail = self.tail;
        if old_tail == NONE {
            node_link.prev = NONE;
            node_link.next = NONE;
            node_link.owner = Some(owner.unwrap_or_else(|| self.id.clone()));
            self.head = slot;
            self.tail = slot;
            self.len += 1;
            return true;
        }
        let Some(tail_node) = store.get_slot_mut(old_tail) else {
            return false;
        };
        let tail_link = link(tail_node);
        if tail_link.owner.as_ref() != Some(&self.id) || tail_link.next != NONE {
            return false;
        }
        tail_link.next = slot;
        let Some(node) = store.get_slot_mut(slot) else {
            return false;
        };
        let node_link = link(node);
        node_link.prev = old_tail;
        node_link.next = NONE;
        node_link.owner = Some(owner.unwrap_or_else(|| self.id.clone()));
        self.tail = slot;
        self.len += 1;
        true
    }

    /// Prepends `slot` to the front of the list.
    ///
    /// Returns `true` if inserted, or `false` without mutating the list if `slot` is absent,
    /// already linked, out of the valid index range (`< usize::MAX - 1`), or the current
    /// head does not match `store`.
    #[inline]
    pub fn push_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        self.link_front(store, slot, None, link)
    }

    #[inline]
    fn link_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        owner: Option<ListIdentity>,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if slot >= NONE {
            return false;
        }
        let Some(node) = store.get_slot_mut(slot) else {
            return false;
        };
        let node_link = link(node);
        if node_link.is_linked() {
            return false;
        }
        let old_head = self.head;
        if old_head == NONE {
            node_link.prev = NONE;
            node_link.next = NONE;
            node_link.owner = Some(owner.unwrap_or_else(|| self.id.clone()));
            self.head = slot;
            self.tail = slot;
            self.len += 1;
            return true;
        }
        let Some(head_node) = store.get_slot_mut(old_head) else {
            return false;
        };
        let head_link = link(head_node);
        if head_link.owner.as_ref() != Some(&self.id) || head_link.prev != NONE {
            return false;
        }
        head_link.prev = slot;
        let Some(node) = store.get_slot_mut(slot) else {
            return false;
        };
        let node_link = link(node);
        node_link.prev = NONE;
        node_link.next = old_head;
        node_link.owner = Some(owner.unwrap_or_else(|| self.id.clone()));
        self.head = slot;
        self.len += 1;
        true
    }

    /// Removes and returns the front slot, or `None` if empty or the slot cannot be unlinked.
    #[inline]
    pub fn pop_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        let slot = self.front()?;
        self.unlink(store, slot, &mut link).then_some(slot)
    }

    /// Removes and returns the back slot, or `None` if empty or the slot cannot be unlinked.
    #[inline]
    pub fn pop_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        let slot = self.back()?;
        self.unlink(store, slot, &mut link).then_some(slot)
    }

    /// Unlinks `slot` from this list.
    ///
    /// Returns `true` if `slot` was unlinked, or `false` without modifying anything if the list is
    /// empty, `slot` is absent or unlinked, `slot` belongs to another list, or its
    /// boundary/neighbor links disagree with this list.
    #[inline]
    pub fn unlink<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        self.detach(store, slot, link).is_some()
    }

    #[inline]
    fn detach<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<ListIdentity> {
        if self.len == 0 || slot >= NONE {
            return None;
        }
        let node = store.get_slot_mut(slot)?;
        let (prev, next) = {
            let l = link(node);
            if l.owner.as_ref() != Some(&self.id) {
                return None;
            }
            (l.prev, l.next)
        };
        if prev == NONE {
            if self.head != slot {
                return None;
            }
        } else if self.head == slot {
            return None;
        }
        if next == NONE {
            if self.tail != slot {
                return None;
            }
        } else if self.tail == slot {
            return None;
        }
        let min_len = 1 + usize::from(prev != NONE) + usize::from(next != NONE);
        if self.len < min_len {
            return None;
        }
        // Validate neighbor ownership and back-links before mutating so a mismatched call never
        // corrupts state.
        if prev != NONE {
            let prev_node = store.get_slot_mut(prev)?;
            let prev_link = link(prev_node);
            if prev_link.owner.as_ref() != Some(&self.id) || prev_link.next != slot {
                return None;
            }
        }
        if next != NONE {
            let next_node = store.get_slot_mut(next)?;
            let next_link = link(next_node);
            if next_link.owner.as_ref() != Some(&self.id) || next_link.prev != slot {
                return None;
            }
        }

        if prev != NONE {
            let prev_node = store.get_slot_mut(prev)?;
            link(prev_node).next = next;
        } else {
            self.head = next;
        }
        if next != NONE {
            let next_node = store.get_slot_mut(next)?;
            link(next_node).prev = prev;
        } else {
            self.tail = prev;
        }
        let node = store.get_slot_mut(slot)?;
        let owner = link(node).detach();
        self.len -= 1;
        owner
    }

    /// Moves an already-linked `slot` to the back of this list in `O(1)` time (for example, to
    /// record an LRU access).
    ///
    /// Returns `true` if `slot` is now at the back, or `false` without mutating if `slot` does not
    /// belong to this list, cannot be unlinked, or the back does not match `store`.
    #[inline]
    pub fn move_to_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if !self.tail_matches(store, &mut link) {
            return false;
        }
        if self.tail == slot {
            return true;
        }
        let Some(owner) = self.detach(store, slot, &mut link) else {
            return false;
        };
        self.link_back(store, slot, Some(owner), link)
    }

    /// Moves an already-linked `slot` to the front of this list in `O(1)` time.
    ///
    /// Returns `true` if `slot` is now at the front, or `false` without mutating if `slot` does
    /// not belong to this list or could not be unlinked from it.
    ///
    /// # Panics
    ///
    /// Panics if `slot` unlinks cleanly but cannot be pushed to the front of `store`.
    #[inline]
    pub fn move_to_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if !self.head_matches(store, &mut link) {
            return false;
        }
        if self.head == slot {
            return true;
        }
        let Some(owner) = self.detach(store, slot, &mut link) else {
            return false;
        };
        self.link_front(store, slot, Some(owner), link)
    }

    /// Moves all nodes from `other` onto the back of `self`, leaving `other` empty.
    ///
    /// Returns false without changing either list if a checked link does not match the store.
    /// Checks the boundaries when the destination is empty, or the destination's tail and the
    /// entire source chain when both lists are populated.
    pub fn append<S: SlotStore + ?Sized>(
        &mut self,
        other: &mut Self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if other.is_empty() {
            return true;
        }
        if self.is_empty() {
            if !other.head_matches(store, &mut link) || !other.tail_matches(store, &mut link) {
                return false;
            }
            swap(self, other);
            return true;
        }
        let Some(len) = self.len.checked_add(other.len) else {
            return false;
        };
        if !self.tail_matches(store, &mut link) || !other.chain_matches(store, &mut link) {
            return false;
        }

        let mut cursor = other.head;
        for _ in 0..other.len {
            let Some(node) = store.get_slot_mut(cursor) else {
                return false;
            };
            let node_link = link(node);
            node_link.owner = Some(self.id.clone());
            cursor = node_link.next;
        }
        let Some(tail_node) = store.get_slot_mut(self.tail) else {
            return false;
        };
        link(tail_node).next = other.head;
        let Some(head_node) = store.get_slot_mut(other.head) else {
            return false;
        };
        link(head_node).prev = self.tail;
        self.tail = other.tail;
        self.len = len;
        other.head = NONE;
        other.tail = NONE;
        other.len = 0;
        true
    }

    /// Unlinks every node in `O(len)` time, resetting each node's [`ListLink`].
    ///
    /// Returns false without changing the list if its linked chain does not match the store.
    pub fn clear<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if !self.chain_matches(store, &mut link) {
            return false;
        }
        let mut cursor = self.head;
        for _ in 0..self.len {
            let Some(node) = store.get_slot_mut(cursor) else {
                return false;
            };
            let node_link = link(node);
            cursor = node_link.next;
            drop(node_link.detach());
        }
        self.head = NONE;
        self.tail = NONE;
        self.len = 0;
        true
    }

    #[inline]
    fn head_matches<S: SlotStore + ?Sized>(
        &self,
        store: &mut S,
        link: &mut impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        store.get_slot_mut(self.head).is_some_and(|node| {
            let head = link(node);
            head.owner.as_ref() == Some(&self.id) && head.prev == NONE
        })
    }

    #[inline]
    fn tail_matches<S: SlotStore + ?Sized>(
        &self,
        store: &mut S,
        link: &mut impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        store.get_slot_mut(self.tail).is_some_and(|node| {
            let tail = link(node);
            tail.owner.as_ref() == Some(&self.id) && tail.next == NONE
        })
    }

    fn chain_matches<S: SlotStore + ?Sized>(
        &self,
        store: &mut S,
        link: &mut impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        let mut cursor = self.head;
        let mut previous = NONE;
        for _ in 0..self.len {
            if cursor >= NONE {
                return false;
            }
            let Some(node) = store.get_slot_mut(cursor) else {
                return false;
            };
            let current = link(node);
            if current.owner.as_ref() != Some(&self.id) || current.prev != previous {
                return false;
            }
            previous = cursor;
            cursor = current.next;
        }
        previous == self.tail && cursor == NONE
    }

    /// Iterates over the linked slot indices from front to back (and supports double-ended
    /// iteration from back to front).
    pub fn iter<'a, S, F>(&self, store: &'a S, link: F) -> ListIter<'a, S, F>
    where
        S: SlotStore + ?Sized,
        F: Fn(&S::Item) -> &ListLink,
    {
        ListIter {
            store,
            link,
            front: self.head,
            back: self.tail,
            remaining: self.len,
        }
    }
}

/// Double-ended iterator over slot indices in a [`ListHead`].
pub struct ListIter<'a, S: ?Sized, F> {
    store: &'a S,
    link: F,
    front: usize,
    back: usize,
    remaining: usize,
}

impl<S, F> Iterator for ListIter<'_, S, F>
where
    S: SlotStore + ?Sized,
    F: Fn(&S::Item) -> &ListLink,
{
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.remaining == 0 || self.front >= NONE {
            return None;
        }
        let current = self.front;
        self.remaining -= 1;
        if self.remaining == 0 {
            self.front = NONE;
            self.back = NONE;
        } else {
            self.front = self
                .store
                .get_slot(current)
                .map_or(NONE, |item| (self.link)(item).next);
        }
        Some(current)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<S, F> DoubleEndedIterator for ListIter<'_, S, F>
where
    S: SlotStore + ?Sized,
    F: Fn(&S::Item) -> &ListLink,
{
    fn next_back(&mut self) -> Option<usize> {
        if self.remaining == 0 || self.back >= NONE {
            return None;
        }
        let current = self.back;
        self.remaining -= 1;
        if self.remaining == 0 {
            self.front = NONE;
            self.back = NONE;
        } else {
            self.back = self
                .store
                .get_slot(current)
                .map_or(NONE, |item| (self.link)(item).prev);
        }
        Some(current)
    }
}

impl<S, F> ExactSizeIterator for ListIter<'_, S, F>
where
    S: SlotStore + ?Sized,
    F: Fn(&S::Item) -> &ListLink,
{
}

#[cfg(test)]
#[path = "../../tests/unit/collections/intrusive_list.rs"]
mod tests;
