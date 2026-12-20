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
    /// Tracks whether a slot is currently live (evictable or pinned) so `on_unpin` ignores
    /// unknown or removed slots.
    present: Vec<bool>,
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
        let mut present = Vec::with_capacity(capacity);
        present.resize(capacity, false);
        Self {
            links,
            present,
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
}

impl<K> EvictionPolicy<K> for LruEviction<K> {
    fn reserve_slots(&mut self, capacity: usize) -> Result<(), std::collections::TryReserveError> {
        if capacity <= self.links.len() {
            return Ok(());
        }
        self.links.try_reserve(capacity - self.links.len())?;
        self.present.try_reserve(capacity - self.present.len())?;
        self.links.resize_with(capacity, ListLink::new);
        self.present.resize(capacity, false);
        Ok(())
    }

    fn on_insert(&mut self, slot: usize, _key: &K) {
        if slot >= isize::MAX as usize / size_of::<ListLink>() {
            return;
        }
        if slot >= self.links.len() && self.reserve_slots(slot + 1).is_err() {
            return;
        }
        let linked = if self.links[slot].is_linked() {
            self.order.move_to_back(&mut self.links, slot, |l| l)
        } else {
            self.order.push_back(&mut self.links, slot, |l| l)
        };
        if linked {
            self.present[slot] = true;
        }
    }

    fn on_hit(&mut self, slot: usize, _key: &K) {
        if self.links.get(slot).is_some_and(ListLink::is_linked) {
            let _ = self.order.move_to_back(&mut self.links, slot, |l| l);
        }
    }

    fn on_pin(&mut self, slot: usize) {
        let _ = self.order.unlink(&mut self.links, slot, |l| l);
    }

    fn on_unpin(&mut self, slot: usize) {
        if self.present.get(slot).copied().unwrap_or(false) && !self.links[slot].is_linked() {
            let _ = self.order.push_back(&mut self.links, slot, |l| l);
        }
    }

    fn on_remove(&mut self, slot: usize) {
        let _ = self.order.unlink(&mut self.links, slot, |l| l);
        if let Some(p) = self.present.get_mut(slot) {
            *p = false;
        }
    }

    fn evict_victim(&mut self) -> Option<usize> {
        let slot = self.order.pop_front(&mut self.links, |l| l)?;
        self.present[slot] = false;
        Some(slot)
    }
}
