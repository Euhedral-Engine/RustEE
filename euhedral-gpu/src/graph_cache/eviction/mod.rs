//! Eviction policy seam and built-in LRU and LFU policies for graph caches.

use std::collections::TryReserveError;

pub mod lfu;
pub mod lru;

pub use lfu::LfuEviction;
pub use lru::LruEviction;

/// Eviction policy seam for [`CacheCore`](super::CacheCore), [`GraphCache`](super::GraphCache), and
/// [`SharedGraphCache`](super::SharedGraphCache).
///
/// Tracks dense slab slot indices `0..N`. Plain single-owner interface (`&mut self`, not thread
/// safe): the owning cache provides exclusion.
///
/// # Contract
/// - `on_insert(slot, key)` registers a newly inserted idle slot as evictable.
/// - `on_hit(slot, key)` records an access on an existing slot (idle or pinned).
/// - `on_pin(slot)` excludes a checked-out slot from victim selection while preserving policy state.
/// - `on_unpin(slot)` returns a previously pinned slot to the evictable set.
/// - `on_remove(slot)` permanently removes a slot on discard or `retain`; it is not called after
///   `evict_victim`, which already pops the victim.
/// - `evict_victim()` pops and returns the least-preferred evictable slot, or `None` if empty or
///   all slots are pinned. It must never return a pinned slot.
pub trait EvictionPolicy<K> {
    /// Reserves policy storage for every slot the cache can supply.
    /// The cache calls this during construction. Policies without slot storage can return `Ok(())`.
    fn reserve_slots(&mut self, capacity: usize) -> Result<(), TryReserveError>;

    /// Registers a newly inserted idle slot. The cache supplies a dense, representable slab index.
    fn on_insert(&mut self, slot: usize, key: &K);
    /// Records an access on an existing slot.
    fn on_hit(&mut self, slot: usize, key: &K);
    /// Excludes a checked-out slot from victim selection while preserving policy state.
    fn on_pin(&mut self, slot: usize);
    /// Returns a previously pinned slot to the evictable set.
    fn on_unpin(&mut self, slot: usize);
    /// Permanently removes a slot on discard or `retain` (not called after `evict_victim`).
    fn on_remove(&mut self, slot: usize);
    /// Pops and returns the least-preferred evictable slot, or `None` if all slots are pinned.
    fn evict_victim(&mut self) -> Option<usize>;
}
