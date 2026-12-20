//! Intrusive index-based doubly-linked list operating over a [`Slab`] or slice.

use std::sync::atomic::{AtomicU64, Ordering};

use super::Slab;

/// Sentinel stored in [`ListLink`] when a node is not linked into any list.
const UNLINKED: usize = usize::MAX;
/// Sentinel marking the absent predecessor of a list head or successor of a list tail.
const NONE: usize = usize::MAX - 1;
/// Sentinel owner identity marking an unlinked [`ListLink`] or an unused [`ListHead`].
const NO_OWNER: u64 = 0;

/// Monotonic source of distinct non-zero identities for [`ListHead`].
static NEXT_LIST_ID: AtomicU64 = AtomicU64::new(1);

fn next_list_id(next: &AtomicU64) -> u64 {
    // Relaxed: list identities only need uniqueness across instances, not inter-thread ordering.
    next.try_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
        if id == NO_OWNER {
            return None;
        }
        Some(id.wrapping_add(1))
    })
    .expect("ListHead identity counter exhausted")
}

/// Indexed storage whose elements can be reached by dense `usize` slot index.
///
/// Implemented for [`Slab<T>`](super::Slab), `[T]`, and `Vec<T>`.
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
    owner: u64,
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
            owner: NO_OWNER,
        }
    }

    /// Returns `true` if this link is currently part of a list.
    #[inline]
    pub const fn is_linked(&self) -> bool {
        self.owner != NO_OWNER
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
    fn reset(&mut self) {
        self.prev = UNLINKED;
        self.next = UNLINKED;
        self.owner = NO_OWNER;
    }
}

/// Head of an intrusive doubly-linked list whose nodes live in a [`SlotStore`] (such as a
/// [`Slab`] or slice).
///
/// Multiple independent `ListHead`s may share one backing storage (for example, a ready queue and
/// per-resource waiter lists over a single `Slab<Op>`). Push, pop, unlink, and LRU move operations
/// run in `O(1)` time; [`clear`](Self::clear) runs in `O(len)` time; [`append`](Self::append) runs
/// in `O(1)` time when either list is empty and `O(other.len())` time when both are non-empty to
/// transfer node ownership. All operations perform zero heap allocations.
///
/// # Structural invariant checks
///
/// - Each `ListHead` lazily acquires a unique non-zero identity on its first push and stamps every
///   linked node's [`ListLink`] with that identity until the node is unlinked or moved via
///   [`append`](Self::append).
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
    id: u64,
}

impl Default for ListHead {
    fn default() -> Self {
        Self::new()
    }
}

impl ListHead {
    /// Creates an empty list head.
    pub const fn new() -> Self {
        Self {
            head: NONE,
            tail: NONE,
            len: 0,
            id: NO_OWNER,
        }
    }

    fn ensure_id(&mut self) -> u64 {
        if self.id == NO_OWNER {
            self.id = next_list_id(&NEXT_LIST_ID);
        }
        self.id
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
    /// already linked, or out of the valid index range (`< usize::MAX - 1`).
    ///
    /// # Panics
    ///
    /// Panics if the list is non-empty and its tail slot does not match `store`.
    #[inline]
    pub fn push_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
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
            let id = self.ensure_id();
            node_link.prev = NONE;
            node_link.next = NONE;
            node_link.owner = id;
            self.head = slot;
            self.tail = slot;
            self.len += 1;
            return true;
        }
        let my_id = self.id;
        assert!(
            my_id != NO_OWNER,
            "non-empty list must have a valid owner id"
        );
        let tail_node = store
            .get_slot_mut(old_tail)
            .expect("list tail must exist in storage");
        let tail_link = link(tail_node);
        assert!(
            tail_link.owner == my_id && tail_link.next == NONE,
            "list tail does not match storage"
        );
        tail_link.next = slot;
        let node = store.get_slot_mut(slot).expect("validated node must exist");
        let node_link = link(node);
        node_link.prev = old_tail;
        node_link.next = NONE;
        node_link.owner = my_id;
        self.tail = slot;
        self.len += 1;
        true
    }

    /// Prepends `slot` to the front of the list.
    ///
    /// Returns `true` if inserted, or `false` without mutating the list if `slot` is absent,
    /// already linked, or out of the valid index range (`< usize::MAX - 1`).
    ///
    /// # Panics
    ///
    /// Panics if the list is non-empty and its head slot does not match `store`.
    #[inline]
    pub fn push_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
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
            let id = self.ensure_id();
            node_link.prev = NONE;
            node_link.next = NONE;
            node_link.owner = id;
            self.head = slot;
            self.tail = slot;
            self.len += 1;
            return true;
        }
        let my_id = self.id;
        assert!(
            my_id != NO_OWNER,
            "non-empty list must have a valid owner id"
        );
        let head_node = store
            .get_slot_mut(old_head)
            .expect("list head must exist in storage");
        let head_link = link(head_node);
        assert!(
            head_link.owner == my_id && head_link.prev == NONE,
            "list head does not match storage"
        );
        head_link.prev = slot;
        let node = store.get_slot_mut(slot).expect("validated node must exist");
        let node_link = link(node);
        node_link.prev = NONE;
        node_link.next = old_head;
        node_link.owner = my_id;
        self.head = slot;
        self.len += 1;
        true
    }

    /// Removes and returns the slot index at the front of the list, or `None` if empty.
    ///
    /// # Panics
    ///
    /// Panics if the list is non-empty and its front slot cannot be unlinked from `store`.
    #[inline]
    pub fn pop_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        let slot = self.front()?;
        let removed = self.unlink(store, slot, &mut link);
        assert!(removed, "front slot must unlink cleanly");
        Some(slot)
    }

    /// Removes and returns the slot index at the back of the list, or `None` if empty.
    ///
    /// # Panics
    ///
    /// Panics if the list is non-empty and its back slot cannot be unlinked from `store`.
    #[inline]
    pub fn pop_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        let slot = self.back()?;
        let removed = self.unlink(store, slot, &mut link);
        assert!(removed, "back slot must unlink cleanly");
        Some(slot)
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
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if self.len == 0 || self.id == NO_OWNER || slot >= NONE {
            return false;
        }
        let Some(node) = store.get_slot_mut(slot) else {
            return false;
        };
        let (prev, next) = {
            let l = link(node);
            if !l.is_linked() || l.owner != self.id {
                return false;
            }
            (l.prev, l.next)
        };
        if prev == NONE {
            if self.head != slot {
                return false;
            }
        } else if self.head == slot {
            return false;
        }
        if next == NONE {
            if self.tail != slot {
                return false;
            }
        } else if self.tail == slot {
            return false;
        }
        let min_len = 1 + usize::from(prev != NONE) + usize::from(next != NONE);
        if self.len < min_len {
            return false;
        }
        // Validate neighbor ownership and back-links before mutating so a mismatched call never
        // corrupts state.
        if prev != NONE {
            let Some(prev_node) = store.get_slot_mut(prev) else {
                return false;
            };
            let prev_link = link(prev_node);
            if prev_link.owner != self.id || prev_link.next != slot {
                return false;
            }
        }
        if next != NONE {
            let Some(next_node) = store.get_slot_mut(next) else {
                return false;
            };
            let next_link = link(next_node);
            if next_link.owner != self.id || next_link.prev != slot {
                return false;
            }
        }

        if prev != NONE {
            let prev_node = store
                .get_slot_mut(prev)
                .expect("validated predecessor must exist");
            link(prev_node).next = next;
        } else {
            self.head = next;
        }
        if next != NONE {
            let next_node = store
                .get_slot_mut(next)
                .expect("validated successor must exist");
            link(next_node).prev = prev;
        } else {
            self.tail = prev;
        }
        let node = store.get_slot_mut(slot).expect("validated node must exist");
        link(node).reset();
        self.len -= 1;
        true
    }

    /// Moves an already-linked `slot` to the back of this list in `O(1)` time (for example, to
    /// record an LRU access).
    ///
    /// Returns `true` if `slot` is now at the back, or `false` without mutating if `slot` does not
    /// belong to this list or could not be unlinked from it.
    ///
    /// # Panics
    ///
    /// Panics if `slot` unlinks cleanly but cannot be pushed back into `store`.
    #[inline]
    pub fn move_to_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if self.len > 0 && self.tail == slot {
            if self.id == NO_OWNER {
                return false;
            }
            return store.get_slot_mut(slot).is_some_and(|node| {
                let l = link(node);
                l.is_linked() && l.owner == self.id && l.next == NONE
            });
        }
        if !self.unlink(store, slot, &mut link) {
            return false;
        }
        let pushed = self.push_back(store, slot, link);
        assert!(pushed, "unlinked slot must re-push cleanly");
        true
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
        if self.len > 0 && self.head == slot {
            if self.id == NO_OWNER {
                return false;
            }
            return store.get_slot_mut(slot).is_some_and(|node| {
                let l = link(node);
                l.is_linked() && l.owner == self.id && l.prev == NONE
            });
        }
        if !self.unlink(store, slot, &mut link) {
            return false;
        }
        let pushed = self.push_front(store, slot, link);
        assert!(pushed, "unlinked slot must re-push cleanly");
        true
    }

    /// Moves all nodes from `other` onto the back of `self`, leaving `other` empty.
    ///
    /// Runs in `O(1)` time when either list is empty (transferring `other`'s ownership identity
    /// directly when `self` is empty) and `O(other.len())` time when both lists are non-empty to
    /// relabel `other`'s nodes to `self`'s ownership identity.
    ///
    /// # Panics
    ///
    /// Panics without mutating either list or relabeling any node if both lists are non-empty and
    /// `store` does not match `self`'s tail or any node in `other`.
    pub fn append<S: SlotStore + ?Sized>(
        &mut self,
        other: &mut Self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) {
        if other.is_empty() {
            return;
        }
        assert!(
            other.id != NO_OWNER,
            "non-empty list must have a valid owner id"
        );
        if self.is_empty() {
            self.head = other.head;
            self.tail = other.tail;
            self.len = other.len;
            self.id = other.id;
            other.head = NONE;
            other.tail = NONE;
            other.len = 0;
            other.id = NO_OWNER;
            return;
        }
        assert!(
            self.id != NO_OWNER,
            "non-empty list must have a valid owner id"
        );
        let my_tail = self.tail;
        let other_head = other.head;
        let my_id = self.id;
        let other_id = other.id;

        // Validate `self`'s tail and every node in `other` before mutating so corrupt or
        // mismatched storage panics without leaving partial relabels.
        {
            let tail_node = store
                .get_slot_mut(my_tail)
                .expect("list tail must exist in storage");
            let tail_link = link(tail_node);
            assert!(
                tail_link.owner == my_id && tail_link.next == NONE,
                "list tail does not match storage"
            );
        }
        let mut cursor = other_head;
        let mut expected_prev = NONE;
        for step in 0..other.len {
            assert!(cursor < NONE, "other list node index is invalid");
            let node = store
                .get_slot_mut(cursor)
                .expect("other list node must exist in storage");
            let node_link = link(node);
            assert!(
                node_link.owner == other_id && node_link.prev == expected_prev,
                "other list linkage does not match storage"
            );
            let next = node_link.next;
            if step + 1 == other.len {
                assert!(
                    cursor == other.tail && next == NONE,
                    "other list tail does not match storage"
                );
            } else {
                assert!(next < NONE, "other list ended early in storage");
            }
            expected_prev = cursor;
            cursor = next;
        }

        // Relabel every validated node in `other` to `self`'s identity, then splice.
        let mut cursor = other_head;
        for _ in 0..other.len {
            let node = store
                .get_slot_mut(cursor)
                .expect("validated other list node must exist");
            let node_link = link(node);
            node_link.owner = my_id;
            cursor = node_link.next;
        }
        let tail_node = store
            .get_slot_mut(my_tail)
            .expect("validated list tail must exist");
        link(tail_node).next = other_head;
        let head_node = store
            .get_slot_mut(other_head)
            .expect("validated other list head must exist");
        link(head_node).prev = my_tail;
        self.tail = other.tail;
        self.len += other.len;
        other.head = NONE;
        other.tail = NONE;
        other.len = 0;
        other.id = NO_OWNER;
    }

    /// Unlinks every node in the list in `O(len)` time, resetting each node's [`ListLink`].
    pub fn clear<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) {
        while self.pop_front(store, &mut link).is_some() {}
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
