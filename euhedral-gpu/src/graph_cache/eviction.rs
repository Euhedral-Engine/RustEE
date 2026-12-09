//! Eviction policy seam and default `O(1)` exact global LRU policy for graph caches.

use std::marker::PhantomData;

use euhedral_data_structures::collections::{ListHead, ListLink};

/// Eviction policy seam for `CacheCore`. All methods run under exclusive `&mut self` access.
pub(super) trait EvictionPolicy<K> {
    /// Registers a newly inserted idle slot.
    fn on_insert(&mut self, slot: usize, key: &K);
    /// Records an access on an existing slot.
    fn on_hit(&mut self, slot: usize, key: &K);
    /// Excludes a checked-out slot from victim selection while preserving policy state.
    fn on_pin(&mut self, slot: usize);
    /// Returns a previously pinned slot to the evictable set.
    fn on_unpin(&mut self, slot: usize);
    /// Permanently removes a slot on discard or `retain` (not called after `evict_victim`, which
    /// already pops the victim).
    fn on_remove(&mut self, slot: usize);
    /// Pops and returns the least-preferred evictable slot, or `None` if all slots are pinned.
    fn evict_victim(&mut self) -> Option<usize>;
}

/// Exact global `O(1)` least-recently-used eviction over dense slab slot indices.
pub(super) struct LruEviction<K> {
    links: Vec<ListLink>,
    pub(super) order: ListHead,
    _key: PhantomData<fn(&K)>,
}

impl<K> LruEviction<K> {
    pub(super) fn with_capacity(capacity: usize) -> Self {
        let mut links = Vec::with_capacity(capacity);
        links.resize_with(capacity, ListLink::new);
        Self {
            links,
            order: ListHead::new(),
            _key: PhantomData,
        }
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
