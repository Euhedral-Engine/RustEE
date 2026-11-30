//! Intrusive index-based doubly-linked list operating over a [`Slab`](super::Slab) or slice.

use super::Slab;

/// Sentinel stored in [`ListLink`] when a node is not linked into any list.
const UNLINKED: usize = usize::MAX;
/// Sentinel marking the absent predecessor of a list head or successor of a list tail.
const NONE: usize = usize::MAX - 1;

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

    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        self.get_mut(index)
    }
}

impl<T> SlotStore for [T] {
    type Item = T;

    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        self.get_mut(index)
    }
}

impl<T> SlotStore for Vec<T> {
    type Item = T;

    fn get_slot(&self, index: usize) -> Option<&T> {
        self.as_slice().get(index)
    }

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
        }
    }

    /// Returns `true` if this link is currently part of a list.
    pub const fn is_linked(&self) -> bool {
        self.prev != UNLINKED
    }

    /// Returns the slot index of the predecessor node, or `None` if unlinked or at the head.
    pub const fn prev(&self) -> Option<usize> {
        if self.prev >= NONE {
            None
        } else {
            Some(self.prev)
        }
    }

    /// Returns the slot index of the successor node, or `None` if unlinked or at the tail.
    pub const fn next(&self) -> Option<usize> {
        if self.next >= NONE {
            None
        } else {
            Some(self.next)
        }
    }

    fn reset(&mut self) {
        self.prev = UNLINKED;
        self.next = UNLINKED;
    }
}

/// Head of an intrusive doubly-linked list whose nodes live in a [`SlotStore`] (such as a
/// [`Slab`](super::Slab) or slice).
///
/// Multiple independent `ListHead`s may share one backing storage (for example, a ready queue and
/// per-resource waiter lists over a single `Slab<Op>`). All operations run in `O(1)` time (except
/// [`clear`](Self::clear), which is `O(len)`) and perform zero heap allocations.
///
/// # Structural invariant checks
///
/// - [`push_back`](Self::push_back) and [`push_front`](Self::push_front) return `false` without
///   modifying the list if `slot` is out of bounds, vacant, already linked, or collides with an
///   internal sentinel (`>= usize::MAX - 1`).
/// - [`unlink`](Self::unlink) returns `false` without modifying the list if the list is empty,
///   `slot` is absent or unlinked, or its boundary/neighbor links disagree with this list.
/// - `ListHead` is intentionally neither `Copy` nor `Clone` so two heads cannot alias the same
///   linked nodes.
///
/// Plain single-owner structure: all mutations require `&mut self`.
#[derive(Debug, PartialEq, Eq)]
pub struct ListHead {
    head: usize,
    tail: usize,
    len: usize,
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
        }
    }

    /// Returns the slot index at the front of the list, or `None` if empty.
    pub const fn front(&self) -> Option<usize> {
        if self.head == NONE {
            None
        } else {
            Some(self.head)
        }
    }

    /// Returns the slot index at the back of the list, or `None` if empty.
    pub const fn back(&self) -> Option<usize> {
        if self.tail == NONE {
            None
        } else {
            Some(self.tail)
        }
    }

    /// Returns the number of linked nodes.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the list contains no nodes.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Appends `slot` to the back of the list.
    ///
    /// Returns `true` if inserted, or `false` without mutating the list if `slot` is absent,
    /// already linked, or out of the valid index range (`< usize::MAX - 1`).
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
        node_link.prev = old_tail;
        node_link.next = NONE;
        if old_tail != NONE {
            let tail_node = store
                .get_slot_mut(old_tail)
                .expect("list tail must exist in storage");
            link(tail_node).next = slot;
        } else {
            self.head = slot;
        }
        self.tail = slot;
        self.len += 1;
        true
    }

    /// Prepends `slot` to the front of the list.
    ///
    /// Returns `true` if inserted, or `false` without mutating the list if `slot` is absent,
    /// already linked, or out of the valid index range (`< usize::MAX - 1`).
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
        node_link.prev = NONE;
        node_link.next = old_head;
        if old_head != NONE {
            let head_node = store
                .get_slot_mut(old_head)
                .expect("list head must exist in storage");
            link(head_node).prev = slot;
        } else {
            self.tail = slot;
        }
        self.head = slot;
        self.len += 1;
        true
    }

    /// Removes and returns the slot index at the front of the list, or `None` if empty.
    pub fn pop_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        let slot = self.front()?;
        let removed = self.unlink(store, slot, &mut link);
        debug_assert!(removed, "front slot must unlink cleanly");
        Some(slot)
    }

    /// Removes and returns the slot index at the back of the list, or `None` if empty.
    pub fn pop_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        let slot = self.back()?;
        let removed = self.unlink(store, slot, &mut link);
        debug_assert!(removed, "back slot must unlink cleanly");
        Some(slot)
    }

    /// Unlinks `slot` from this list.
    ///
    /// Returns `true` if `slot` was unlinked, or `false` without modifying anything if the list is
    /// empty, `slot` is absent or unlinked, or `slot`'s boundary/neighbor links disagree with this
    /// list.
    pub fn unlink<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if self.len == 0 || slot >= NONE {
            return false;
        }
        let Some(node) = store.get_slot_mut(slot) else {
            return false;
        };
        let (prev, next) = {
            let l = link(node);
            if !l.is_linked() {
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
        // Validate neighbor back-links before mutating so a mismatched call never corrupts state.
        if prev != NONE {
            let Some(prev_node) = store.get_slot_mut(prev) else {
                return false;
            };
            if link(prev_node).next != slot {
                return false;
            }
        }
        if next != NONE {
            let Some(next_node) = store.get_slot_mut(next) else {
                return false;
            };
            if link(next_node).prev != slot {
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
    /// Returns `true` if `slot` is now at the back, or `false` if `slot` could not be unlinked
    /// from this list.
    pub fn move_to_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if self.len > 0 && self.tail == slot {
            return store
                .get_slot_mut(slot)
                .is_some_and(|node| link(node).is_linked());
        }
        if !self.unlink(store, slot, &mut link) {
            return false;
        }
        let pushed = self.push_back(store, slot, link);
        debug_assert!(pushed, "unlinked slot must re-push cleanly");
        true
    }

    /// Moves an already-linked `slot` to the front of this list in `O(1)` time.
    ///
    /// Returns `true` if `slot` is now at the front, or `false` if `slot` could not be unlinked
    /// from this list.
    pub fn move_to_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        if self.len > 0 && self.head == slot {
            return store
                .get_slot_mut(slot)
                .is_some_and(|node| link(node).is_linked());
        }
        if !self.unlink(store, slot, &mut link) {
            return false;
        }
        let pushed = self.push_front(store, slot, link);
        debug_assert!(pushed, "unlinked slot must re-push cleanly");
        true
    }

    /// Moves all nodes from `other` onto the back of `self` in `O(1)` time, leaving `other` empty.
    pub fn append<S: SlotStore + ?Sized>(
        &mut self,
        other: &mut Self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) {
        if other.is_empty() {
            return;
        }
        if self.is_empty() {
            self.head = other.head;
            self.tail = other.tail;
            self.len = other.len;
        } else {
            let my_tail = self.tail;
            let other_head = other.head;
            let tail_node = store
                .get_slot_mut(my_tail)
                .expect("list tail must exist in storage");
            link(tail_node).next = other_head;
            let head_node = store
                .get_slot_mut(other_head)
                .expect("other list head must exist in storage");
            link(head_node).prev = my_tail;
            self.tail = other.tail;
            self.len += other.len;
        }
        other.head = NONE;
        other.tail = NONE;
        other.len = 0;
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
        if self.remaining == 0 || self.front == NONE {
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
        if self.remaining == 0 || self.back == NONE {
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
}
