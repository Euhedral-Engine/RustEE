//! Intrusive index-based doubly-linked list operating over a [`Slab`](super::Slab) or slice.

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

fn next_list_id() -> u64 {
    // Relaxed: list identities only need uniqueness across instances, not inter-thread ordering.
    let id = NEXT_LIST_ID.fetch_add(1, Ordering::Relaxed);
    assert!(id != NO_OWNER, "ListHead identity counter exhausted");
    id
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
/// [`Slab`](super::Slab) or slice).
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
            self.id = next_list_id();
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
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    struct Node {
        primary: ListLink,
        secondary: ListLink,
    }

    impl Node {
        fn new() -> Self {
            Self {
                primary: ListLink::new(),
                secondary: ListLink::new(),
            }
        }
    }

    #[test]
    fn push_pop_unlink_and_double_ended_iter_over_slab() {
        let mut slab = Slab::with_capacity(8);
        let a = slab.insert(Node::new());
        let b = slab.insert(Node::new());
        let c = slab.insert(Node::new());
        let d = slab.insert(Node::new());

        let mut list = ListHead::new();
        assert!(list.is_empty());
        assert_eq!(list.front(), None);
        assert_eq!(list.back(), None);

        assert!(list.push_back(&mut slab, b, |n| &mut n.primary));
        assert!(list.push_front(&mut slab, a, |n| &mut n.primary));
        assert!(list.push_back(&mut slab, c, |n| &mut n.primary));
        assert!(list.push_back(&mut slab, d, |n| &mut n.primary));
        assert_eq!(list.len(), 4);
        assert_eq!(list.front(), Some(a));
        assert_eq!(list.back(), Some(d));

        let forward: Vec<usize> = list.iter(&slab, |n| &n.primary).collect();
        let reverse: Vec<usize> = list.iter(&slab, |n| &n.primary).rev().collect();
        assert_eq!(forward, vec![a, b, c, d]);
        assert_eq!(reverse, vec![d, c, b, a]);

        // Interleaved double-ended iteration.
        let mut it = list.iter(&slab, |n| &n.primary);
        assert_eq!(it.len(), 4);
        assert_eq!(it.next(), Some(a));
        assert_eq!(it.next_back(), Some(d));
        assert_eq!(it.next(), Some(b));
        assert_eq!(it.next_back(), Some(c));
        assert_eq!(it.next(), None);
        assert_eq!(it.next_back(), None);

        // Unlink middle, pop back, pop front.
        assert!(list.unlink(&mut slab, b, |n| &mut n.primary));
        assert!(!slab[b].primary.is_linked());
        assert_eq!(list.pop_back(&mut slab, |n| &mut n.primary), Some(d));
        assert_eq!(list.pop_front(&mut slab, |n| &mut n.primary), Some(a));
        assert_eq!(list.front(), Some(c));
        assert_eq!(list.back(), Some(c));
        assert_eq!(list.pop_front(&mut slab, |n| &mut n.primary), Some(c));
        assert!(list.is_empty());
        assert_eq!(list.pop_front(&mut slab, |n| &mut n.primary), None);
        assert_eq!(list.pop_back(&mut slab, |n| &mut n.primary), None);
    }

    #[test]
    fn move_to_back_and_move_to_front_support_lru_order() {
        let mut slab = Slab::with_capacity(4);
        let a = slab.insert(Node::new());
        let b = slab.insert(Node::new());
        let c = slab.insert(Node::new());

        let mut lru = ListHead::new();
        assert!(lru.push_back(&mut slab, a, |n| &mut n.primary));
        assert!(lru.push_back(&mut slab, b, |n| &mut n.primary));
        assert!(lru.push_back(&mut slab, c, |n| &mut n.primary));

        // Moving already-at-back is a no-op returning true.
        assert!(lru.move_to_back(&mut slab, c, |n| &mut n.primary));
        assert_eq!(
            lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a, b, c]
        );

        // Move head to back.
        assert!(lru.move_to_back(&mut slab, a, |n| &mut n.primary));
        assert_eq!(
            lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![b, c, a]
        );

        // Move tail to front.
        assert!(lru.move_to_front(&mut slab, a, |n| &mut n.primary));
        assert_eq!(
            lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a, b, c]
        );

        // Moving an unlinked node returns false without corrupting the list.
        let d = slab.insert(Node::new());
        assert!(!lru.move_to_back(&mut slab, d, |n| &mut n.primary));
        assert!(!lru.move_to_front(&mut slab, d, |n| &mut n.primary));
        assert_eq!(
            lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a, b, c]
        );
    }

    #[test]
    fn guards_refuse_double_push_vacant_slots_and_cross_list_boundary_unlinks() {
        let mut slab = Slab::with_capacity(4);
        let a = slab.insert(Node::new());
        let b = slab.insert(Node::new());
        let vacant = slab.insert(Node::new());
        slab.remove(vacant);

        let mut list_a = ListHead::new();
        let mut list_b = ListHead::new();

        // Out of bounds, vacant, and sentinel slots are refused.
        assert!(!list_a.push_back(&mut slab, vacant, |n| &mut n.primary));
        assert!(!list_a.push_back(&mut slab, 99, |n| &mut n.primary));
        assert!(!list_a.push_front(&mut slab, usize::MAX, |n| &mut n.primary));
        assert!(!list_a.push_back(&mut slab, usize::MAX - 1, |n| &mut n.primary));

        // Double push is refused without corrupting pointers.
        assert!(list_a.push_back(&mut slab, a, |n| &mut n.primary));
        assert!(!list_a.push_back(&mut slab, a, |n| &mut n.primary));
        assert!(!list_a.push_front(&mut slab, a, |n| &mut n.primary));
        assert!(!list_b.push_back(&mut slab, a, |n| &mut n.primary));
        assert_eq!(list_a.len(), 1);
        assert!(list_b.is_empty());

        // Unlinking an unlinked node returns false.
        assert!(!list_a.unlink(&mut slab, b, |n| &mut n.primary));

        // Cross-list unlink of a head/tail node is refused without corrupting either list.
        assert!(list_b.push_back(&mut slab, b, |n| &mut n.primary));
        assert!(!list_b.unlink(&mut slab, a, |n| &mut n.primary));
        assert!(!list_a.unlink(&mut slab, b, |n| &mut n.primary));
        assert_eq!(
            list_a.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a]
        );
        assert_eq!(
            list_b.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![b]
        );
    }

    #[test]
    fn multiple_independent_links_and_append_work_over_vec_and_slice() {
        let mut nodes = vec![Node::new(), Node::new(), Node::new(), Node::new()];
        let mut list1 = ListHead::new();
        let mut list2 = ListHead::new();
        let mut secondary = ListHead::new();

        assert!(list1.push_back(&mut nodes, 0, |n| &mut n.primary));
        assert!(list1.push_back(&mut nodes, 1, |n| &mut n.primary));
        assert!(list2.push_back(&mut nodes, 2, |n| &mut n.primary));
        assert!(list2.push_back(&mut nodes, 3, |n| &mut n.primary));

        // Same nodes simultaneously in a second orthogonal list.
        assert!(secondary.push_front(nodes.as_mut_slice(), 0, |n| &mut n.secondary));
        assert!(secondary.push_front(nodes.as_mut_slice(), 3, |n| &mut n.secondary));

        list1.append(&mut list2, &mut nodes, |n| &mut n.primary);
        assert!(list2.is_empty());
        assert_eq!(
            list1.iter(&nodes, |n| &n.primary).collect::<Vec<_>>(),
            vec![0, 1, 2, 3]
        );
        assert_eq!(
            secondary
                .iter(nodes.as_slice(), |n| &n.secondary)
                .collect::<Vec<_>>(),
            vec![3, 0]
        );

        list1.clear(&mut nodes, |n| &mut n.primary);
        assert!(list1.is_empty());
        for node in &nodes {
            assert!(!node.primary.is_linked());
        }
        assert_eq!(secondary.len(), 2);
    }

    #[test]
    fn cross_list_interior_unlink_and_moves_are_refused_without_mutation() {
        let mut slab = Slab::with_capacity(8);
        let a0 = slab.insert(Node::new());
        let a1 = slab.insert(Node::new());
        let a2 = slab.insert(Node::new());
        let b0 = slab.insert(Node::new());
        let b1 = slab.insert(Node::new());
        let b2 = slab.insert(Node::new());

        let mut list_a = ListHead::new();
        let mut list_b = ListHead::new();
        for slot in [a0, a1, a2] {
            assert!(list_a.push_back(&mut slab, slot, |n| &mut n.primary));
        }
        for slot in [b0, b1, b2] {
            assert!(list_b.push_back(&mut slab, slot, |n| &mut n.primary));
        }

        assert!(!list_b.unlink(&mut slab, a1, |n| &mut n.primary));
        assert!(!list_b.move_to_back(&mut slab, a1, |n| &mut n.primary));
        assert!(!list_b.move_to_front(&mut slab, a1, |n| &mut n.primary));

        assert_eq!(list_a.len(), 3);
        assert_eq!(list_b.len(), 3);
        assert_eq!(
            list_a.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a0, a1, a2]
        );
        assert_eq!(
            list_a.iter(&slab, |n| &n.primary).rev().collect::<Vec<_>>(),
            vec![a2, a1, a0]
        );
        assert_eq!(
            list_b.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![b0, b1, b2]
        );
        assert_eq!(
            list_b.iter(&slab, |n| &n.primary).rev().collect::<Vec<_>>(),
            vec![b2, b1, b0]
        );
        assert!(slab[a1].primary.is_linked());
        assert_eq!(slab[a1].primary.prev(), Some(a0));
        assert_eq!(slab[a1].primary.next(), Some(a2));

        // Even when a separate store holds a linked node at the same slot index as head/tail,
        // move_to_front / move_to_back must verify list ownership.
        let mut other_slab = Slab::with_capacity(2);
        let o0 = other_slab.insert(Node::new());
        let mut list_c = ListHead::new();
        assert!(list_c.push_back(&mut other_slab, o0, |n| &mut n.primary));
        assert_eq!(o0, a0);
        assert!(!list_a.move_to_front(&mut other_slab, o0, |n| &mut n.primary));
        assert!(!list_c.move_to_back(&mut slab, a0, |n| &mut n.primary));

        // Real owner can still unlink `a1`.
        assert!(list_a.unlink(&mut slab, a1, |n| &mut n.primary));
        assert!(!slab[a1].primary.is_linked());
        assert_eq!(
            list_a.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a0, a2]
        );
    }

    #[test]
    fn append_transfers_ownership_for_empty_and_non_empty_targets() {
        let mut slab = Slab::with_capacity(12);
        let a0 = slab.insert(Node::new());
        let a1 = slab.insert(Node::new());
        let a2 = slab.insert(Node::new());
        let b0 = slab.insert(Node::new());
        let b1 = slab.insert(Node::new());
        let b2 = slab.insert(Node::new());
        let c0 = slab.insert(Node::new());
        let c1 = slab.insert(Node::new());
        let c2 = slab.insert(Node::new());

        // Append non-empty `src` into empty `dst` (O(1) ownership transfer).
        let mut dst = ListHead::new();
        let mut src = ListHead::new();
        for slot in [a0, a1, a2] {
            assert!(src.push_back(&mut slab, slot, |n| &mut n.primary));
        }
        dst.append(&mut src, &mut slab, |n| &mut n.primary);
        assert!(src.is_empty());
        assert_eq!(
            dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a0, a1, a2]
        );

        // Reusing `src` assigns a fresh identity; `src` must not be able to unlink `dst`'s nodes.
        for slot in [b0, b1, b2] {
            assert!(src.push_back(&mut slab, slot, |n| &mut n.primary));
        }
        assert!(!src.unlink(&mut slab, a1, |n| &mut n.primary));
        assert!(!dst.unlink(&mut slab, b1, |n| &mut n.primary));

        // Append non-empty `src` onto non-empty `dst` (relabels `src` nodes to `dst`'s identity).
        dst.append(&mut src, &mut slab, |n| &mut n.primary);
        assert!(src.is_empty());
        assert_eq!(
            dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a0, a1, a2, b0, b1, b2]
        );

        // Old source cannot touch appended interior nodes even after receiving new nodes.
        for slot in [c0, c1, c2] {
            assert!(src.push_back(&mut slab, slot, |n| &mut n.primary));
        }
        assert!(!src.unlink(&mut slab, b1, |n| &mut n.primary));
        assert!(!src.move_to_back(&mut slab, b1, |n| &mut n.primary));

        // Destination owns both original and appended interior nodes.
        assert!(dst.move_to_front(&mut slab, b1, |n| &mut n.primary));
        assert!(dst.unlink(&mut slab, a1, |n| &mut n.primary));
        assert!(dst.unlink(&mut slab, b1, |n| &mut n.primary));
        assert_eq!(
            dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a0, a2, b0, b2]
        );

        // Appending an empty list is a no-op.
        let mut empty = ListHead::new();
        dst.append(&mut empty, &mut slab, |n| &mut n.primary);
        assert_eq!(
            dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![a0, a2, b0, b2]
        );
    }

    #[test]
    fn append_panics_without_partial_relabel_on_vacant_slot() {
        let mut slab = Slab::with_capacity(8);
        let d0 = slab.insert(Node::new());
        let d1 = slab.insert(Node::new());
        let o0 = slab.insert(Node::new());
        let o1 = slab.insert(Node::new());
        let o2 = slab.insert(Node::new());

        let mut dst = ListHead::new();
        let mut other = ListHead::new();
        assert!(dst.push_back(&mut slab, d0, |n| &mut n.primary));
        assert!(dst.push_back(&mut slab, d1, |n| &mut n.primary));
        assert!(other.push_back(&mut slab, o0, |n| &mut n.primary));
        assert!(other.push_back(&mut slab, o1, |n| &mut n.primary));
        assert!(other.push_back(&mut slab, o2, |n| &mut n.primary));

        // Corrupt storage by removing `other`'s middle node while still linked.
        assert!(slab.remove(o1).is_some());

        let result = catch_unwind(AssertUnwindSafe(|| {
            dst.append(&mut other, &mut slab, |n| &mut n.primary);
        }));
        assert!(result.is_err());

        // `dst` must stay unchanged and `o0` must not have been partially relabeled to `dst`.
        assert_eq!(
            dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
            vec![d0, d1]
        );
        assert_eq!(slab[o0].primary.owner, other.id);
        assert_ne!(slab[o0].primary.owner, dst.id);
        assert!(!dst.unlink(&mut slab, o0, |n| &mut n.primary));
        assert_eq!(other.len(), 3);
    }

    #[test]
    fn iter_stops_at_unlinked_sentinel_on_mismatched_storage() {
        let mut store_a = vec![Node::new(), Node::new()];
        let store_b = vec![Node::new(), Node::new()];

        let mut list = ListHead::new();
        assert!(list.push_back(&mut store_a, 0, |n| &mut n.primary));
        assert!(list.push_back(&mut store_a, 1, |n| &mut n.primary));

        // `store_b`'s links hold `UNLINKED` (`usize::MAX`); iteration must stop instead of
        // yielding the sentinel.
        let forward: Vec<usize> = list.iter(&store_b, |n| &n.primary).collect();
        let reverse: Vec<usize> = list.iter(&store_b, |n| &n.primary).rev().collect();
        assert_eq!(forward, vec![0]);
        assert_eq!(reverse, vec![1]);
    }

    #[test]
    fn pop_front_and_pop_back_panic_on_mismatched_storage() {
        let mut store_a = vec![Node::new(), Node::new()];
        let mut store_b = vec![Node::new(), Node::new()];

        let mut list = ListHead::new();
        assert!(list.push_back(&mut store_a, 0, |n| &mut n.primary));
        assert!(list.push_back(&mut store_a, 1, |n| &mut n.primary));

        let front_panic = catch_unwind(AssertUnwindSafe(|| {
            list.pop_front(&mut store_b, |n| &mut n.primary);
        }));
        assert!(front_panic.is_err());

        let back_panic = catch_unwind(AssertUnwindSafe(|| {
            list.pop_back(&mut store_b, |n| &mut n.primary);
        }));
        assert!(back_panic.is_err());
    }
}
