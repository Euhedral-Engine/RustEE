//! Exact global `O(1)` least-recently-used eviction over dense slab slot indices.

use std::fmt;
use std::marker::PhantomData;

use euhedral_data_structures::collections::{ListHead, ListLink};

use super::EvictionPolicy;

/// Exact global `O(1)` least-recently-used eviction over dense slab slot indices.
///
/// Plain single-owner policy (`&mut self`, not thread safe); the owning cache provides exclusion.
pub struct LruEviction<K> {
    links: Vec<ListLink>,
    order: ListHead,
    _key: PhantomData<fn(&K)>,
}

impl<K> Default for LruEviction<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K> fmt::Debug for LruEviction<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LruEviction")
            .field("evictable", &self.order.len())
            .finish_non_exhaustive()
    }
}

impl<K> LruEviction<K> {
    /// Creates an empty LRU policy without preallocating.
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// Creates an empty LRU policy preallocated for slot indices `0..capacity`.
    pub fn with_capacity(capacity: usize) -> Self {
        let mut links = Vec::with_capacity(capacity);
        links.resize_with(capacity, ListLink::new);
        Self {
            links,
            order: ListHead::new(),
            _key: PhantomData,
        }
    }

    /// Number of currently evictable (unpinned) slots tracked by this policy.
    pub fn len(&self) -> usize {
        self.order.len()
    }

    /// Returns `true` if no evictable slots are tracked.
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    fn ensure_slot(&mut self, slot: usize) {
        if slot >= self.links.len() {
            self.links.resize_with(slot + 1, ListLink::new);
        }
    }
}

impl<K> EvictionPolicy<K> for LruEviction<K> {
    fn on_insert(&mut self, slot: usize, _key: &K) {
        self.ensure_slot(slot);
        let pushed = self.order.push_back(&mut self.links, slot, |l| l);
        debug_assert!(pushed, "newly inserted slot must link into LRU list");
    }

    fn on_hit(&mut self, slot: usize, _key: &K) {
        if self.links.get(slot).is_some_and(ListLink::is_linked) {
            let moved = self.order.move_to_back(&mut self.links, slot, |l| l);
            debug_assert!(moved, "linked slot must move to back of LRU list");
        }
    }

    fn on_pin(&mut self, slot: usize) {
        let _ = self.order.unlink(&mut self.links, slot, |l| l);
    }

    fn on_unpin(&mut self, slot: usize) {
        self.ensure_slot(slot);
        let pushed = self.order.push_back(&mut self.links, slot, |l| l);
        debug_assert!(pushed, "unpinned slot must link into LRU list");
    }

    fn on_remove(&mut self, slot: usize) {
        let _ = self.order.unlink(&mut self.links, slot, |l| l);
    }

    fn evict_victim(&mut self) -> Option<usize> {
        self.order.pop_front(&mut self.links, |l| l)
    }
}
