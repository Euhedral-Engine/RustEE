//! Exact global least-frequently-used eviction with LRU tie-breaking over dense slab slot indices.

use std::fmt;
use std::marker::PhantomData;

use euhedral_data_structures::collections::IndexedHeap;

use super::EvictionPolicy;

/// Exact global `O(log n)` least-frequently-used eviction with exact LRU tie-breaking over dense
/// slab slot indices.
///
/// Evicts the unpinned slot with the smallest access frequency, breaking ties by least recent
/// access. Preserves access frequency and recency across `on_pin` and `on_unpin`, including hits
/// recorded while pinned.
///
/// Plain single-owner policy (`&mut self`, not thread safe); the owning cache provides exclusion.
pub struct LfuEviction<K> {
    /// Min-heap ordered by `(freq, seq)` over currently evictable (unpinned) slots.
    heap: IndexedHeap<(u64, u64)>,
    /// Per-slot `(freq, seq)` retained across `on_pin` / `on_unpin`; `(0, 0)` when vacant.
    meta: Vec<(u64, u64)>,
    /// Monotonic recency counter for deterministic LRU tie-breaking.
    seq: u64,
    _key: PhantomData<fn(&K)>,
}

impl<K> Default for LfuEviction<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K> fmt::Debug for LfuEviction<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LfuEviction")
            .field("evictable", &self.heap.len())
            .finish_non_exhaustive()
    }
}

impl<K> LfuEviction<K> {
    /// Creates an empty LFU policy without preallocating.
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// Creates an empty LFU policy preallocated for slot indices `0..capacity`.
    pub fn with_capacity(capacity: usize) -> Self {
        let mut meta = Vec::with_capacity(capacity);
        meta.resize(capacity, (0, 0));
        Self {
            heap: IndexedHeap::with_capacity(capacity),
            meta,
            seq: 0,
            _key: PhantomData,
        }
    }

    /// Number of currently evictable (unpinned) slots tracked by this policy.
    pub fn len(&self) -> usize {
        self.heap.len()
    }

    /// Returns `true` if no evictable slots are tracked.
    pub fn is_empty(&self) -> bool {
        self.heap.is_empty()
    }

    #[inline]
    fn next_seq(&mut self) -> u64 {
        self.seq = self.seq.saturating_add(1);
        self.seq
    }
}

impl<K> EvictionPolicy<K> for LfuEviction<K> {
    fn reserve_slots(&mut self, capacity: usize) -> Result<(), std::collections::TryReserveError> {
        if capacity <= self.meta.len() {
            return Ok(());
        }
        self.meta.try_reserve(capacity - self.meta.len())?;
        self.heap.reserve_slots(capacity)?;
        self.meta.resize(capacity, (0, 0));
        Ok(())
    }

    fn on_insert(&mut self, slot: usize, _key: &K) {
        if slot >= isize::MAX as usize / size_of::<(u64, u64)>() {
            return;
        }
        if slot >= self.meta.len() && self.reserve_slots(slot + 1).is_err() {
            return;
        }
        let seq = self.seq.saturating_add(1);
        let entry = (1, seq);
        if self.heap.set(slot, entry).is_err() {
            return;
        }
        self.seq = seq;
        self.meta[slot] = entry;
    }

    fn on_hit(&mut self, slot: usize, _key: &K) {
        let Some(&(freq, _)) = self.meta.get(slot) else {
            return;
        };
        if freq == 0 {
            return;
        }
        let next = (freq.saturating_add(1), self.next_seq());
        self.meta[slot] = next;
        let _ = self.heap.update(slot, next);
    }

    fn on_pin(&mut self, slot: usize) {
        let _ = self.heap.remove(slot);
    }

    fn on_unpin(&mut self, slot: usize) {
        if let Some(&entry) = self.meta.get(slot)
            && entry.0 > 0
        {
            let inserted = self.heap.set(slot, entry);
            debug_assert!(inserted.is_ok(), "slot is already tracked by LFU");
        }
    }

    fn on_remove(&mut self, slot: usize) {
        let _ = self.heap.remove(slot);
        if let Some(entry) = self.meta.get_mut(slot) {
            *entry = (0, 0);
        }
    }

    fn evict_victim(&mut self) -> Option<usize> {
        let (slot, _) = self.heap.pop()?;
        self.meta[slot] = (0, 0);
        Some(slot)
    }
}
