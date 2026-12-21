//! Plain single-owner cache storage behind both `GraphCache` and `SharedGraphCache`.

use std::collections::HashMap;
use std::fmt;
use std::hash::Hash;

use euhedral_data_structures::collections::{ListHead, ListLink, Slab};

use crate::{Gpu, GpuError};

use super::eviction::{EvictionPolicy, LruEviction};
use super::key_state::KeyStates;

pub(super) struct Entry<G: Gpu, K> {
    key: K,
    /// `None` while checked out so the slot index stays stable across checkout and return.
    graph: Option<G::Graph>,
    /// Link inside `KeyBucket::free` while idle.
    key_link: ListLink,
    /// Link inside `CacheCore::idle` while idle.
    idle_link: ListLink,
}

#[derive(Default)]
pub(super) struct KeyBucket {
    free: ListHead,
    in_use: usize,
}

/// Plain single-owner graph-cache core behind [`GraphCache`](super::GraphCache) and
/// [`SharedGraphCache`](super::SharedGraphCache).
///
/// Not thread safe (`&mut self`): concurrent wrappers provide exclusion around it. Every method
/// that removes or evicts graphs returns them to the caller instead of dropping them inside the
/// core so callers can defer drops or drop outside synchronization guards.
pub struct CacheCore<G: Gpu, K, E = LruEviction<K>> {
    pub(super) entries: Slab<Entry<G, K>>,
    pub(super) idle: ListHead,
    pub(super) by_key: HashMap<K, KeyBucket>,
    recording: usize,
    capacity: usize,
    policy: E,
    key_states: KeyStates<K>,
}

impl<G: Gpu, K, E> fmt::Debug for CacheCore<G, K, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CacheCore")
            .field("entries", &self.entries.len())
            .field("idle", &self.idle.len())
            .field("recording", &self.recording)
            .field("capacity", &self.capacity)
            .finish_non_exhaustive()
    }
}

impl<G: Gpu, K, E> CacheCore<G, K, E> {
    /// Number of graphs held (idle or checked out) plus in-flight recording reservations.
    pub fn len(&self) -> usize {
        self.entries.len() + self.recording
    }

    /// Returns `true` when no graphs or recording reservations are active.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Maximum number of instances (clamped to at least 1 at construction).
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns a shared reference to the active eviction policy.
    pub fn policy(&self) -> &E {
        &self.policy
    }

    /// Returns a mutable reference to the active eviction policy.
    ///
    /// Callers must preserve the slot-tracking invariants established by `CacheCore`.
    pub fn policy_mut(&mut self) -> &mut E {
        &mut self.policy
    }

    /// Returns a shared reference to the key-state tracker.
    pub fn key_states(&self) -> &KeyStates<K> {
        &self.key_states
    }

    /// Returns a mutable reference to the key-state tracker.
    pub fn key_states_mut(&mut self) -> &mut KeyStates<K> {
        &mut self.key_states
    }
}

impl<G: Gpu, K: Copy + Eq + Hash> CacheCore<G, K, LruEviction<K>> {
    /// Creates a core with [`LruEviction`] and no key-state tracking (`capacity` clamped to at
    /// least 1).
    pub fn new(capacity: usize) -> Self {
        let capacity = capacity.max(1);
        Self::with_policy(
            capacity,
            LruEviction::with_capacity(capacity),
            KeyStates::empty(),
        )
        .expect("graph cache capacity must fit")
    }

    /// Creates a core with [`LruEviction`] and bounded key-state tracking (`capacity` and
    /// `failed_age_out_uses` each clamped to at least 1).
    pub fn with_key_tracking(capacity: usize, failed_age_out_uses: u64) -> Self {
        let capacity = capacity.max(1);
        Self::with_policy(
            capacity,
            LruEviction::with_capacity(capacity),
            KeyStates::new(capacity, failed_age_out_uses),
        )
        .expect("graph cache capacity must fit")
    }
}

impl<G: Gpu, K: Copy + Eq + Hash, E: EvictionPolicy<K>> CacheCore<G, K, E> {
    /// Creates a core with a caller-supplied eviction policy and key-state tracker (`capacity`
    /// clamped to at least 1).
    pub fn with_policy(
        capacity: usize,
        mut policy: E,
        key_states: KeyStates<K>,
    ) -> Result<Self, GpuError> {
        let capacity = capacity.max(1);
        let mut entries = Slab::new();
        let mut by_key = HashMap::new();
        entries
            .reserve(capacity)
            .map_err(|_| GpuError::Invalid(format!("cannot reserve {capacity} graph entries")))?;
        by_key
            .try_reserve(capacity)
            .map_err(|_| GpuError::Invalid(format!("cannot reserve {capacity} graph keys")))?;
        policy
            .reserve_slots(capacity)
            .map_err(|_| GpuError::Invalid(format!("cannot reserve {capacity} eviction slots")))?;
        Ok(Self {
            entries,
            idle: ListHead::new(),
            by_key,
            recording: 0,
            capacity,
            policy,
            key_states,
        })
    }

    /// Returns `true` if `key` has at least one instance (idle or checked out).
    pub fn contains(&self, key: &K) -> bool {
        self.by_key.contains_key(key)
    }

    /// Returns the slot index of an idle instance for `key`, if any.
    pub fn peek_free_slot(&self, key: &K) -> Option<usize> {
        self.by_key.get(key)?.free.front()
    }

    /// Returns a mutable reference to the idle graph stored in `slot`, or `None` if `slot` is
    /// vacant or checked out.
    pub fn graph_mut(&mut self, slot: usize) -> Option<&mut G::Graph> {
        self.entries.get_mut(slot)?.graph.as_mut()
    }

    /// Notifies the eviction policy that `slot` was accessed, using the slot's stored key.
    ///
    /// Returns `false` without mutating policy state if `slot` is vacant or out of bounds.
    pub fn note_hit(&mut self, slot: usize) -> bool {
        let Some(entry) = self.entries.get(slot) else {
            return false;
        };
        let key = entry.key;
        self.policy.on_hit(slot, &key);
        true
    }

    fn unlink_idle_slot(&mut self, slot: usize, key: K) -> Option<G::Graph> {
        let unlinked = self
            .idle
            .unlink(&mut self.entries, slot, |e| &mut e.idle_link);
        debug_assert!(unlinked, "idle slot must unlink from idle list");
        if let Some(bucket) = self.by_key.get_mut(&key) {
            let unlinked_key = bucket
                .free
                .unlink(&mut self.entries, slot, |e| &mut e.key_link);
            debug_assert!(unlinked_key, "idle slot must unlink from key bucket");
            if bucket.free.is_empty() && bucket.in_use == 0 {
                self.by_key.remove(&key);
            }
        }
        self.entries.remove(slot)?.graph
    }

    fn remove_idle_slot(&mut self, slot: usize) -> Option<G::Graph> {
        let entry = self.entries.get(slot)?;
        entry.graph.as_ref()?;
        let key = entry.key;
        self.policy.on_remove(slot);
        self.unlink_idle_slot(slot, key)
    }

    fn evict_one(&mut self) -> Option<G::Graph> {
        let slot = self.policy.evict_victim()?;
        let entry = self.entries.get(slot)?;
        if entry.graph.is_none() || !entry.idle_link.is_linked() {
            return None;
        }
        self.unlink_idle_slot(slot, entry.key)
    }

    fn insert_idle(&mut self, key: K, graph: G::Graph) -> Result<(), G::Graph> {
        let slot = match self.entries.insert(Entry {
            key,
            graph: Some(graph),
            key_link: ListLink::new(),
            idle_link: ListLink::new(),
        }) {
            Ok(slot) => slot,
            Err(entry) => return Err(entry.graph.expect("new entry owns its graph")),
        };
        let pushed_idle = self
            .idle
            .push_back(&mut self.entries, slot, |e| &mut e.idle_link);
        debug_assert!(pushed_idle, "new slot must link into idle list");
        let pushed_key =
            self.by_key
                .entry(key)
                .or_default()
                .free
                .push_back(&mut self.entries, slot, |e| &mut e.key_link);
        debug_assert!(pushed_key, "new slot must link into key bucket");
        self.policy.on_insert(slot, &key);
        Ok(())
    }

    /// Inserts a newly recorded graph for single-owner use, returning `Ok(evicted)` on success.
    ///
    /// Returns `Err(graph)` untouched without mutating the cache if at capacity and the eviction
    /// policy yields no valid idle victim (for example when every slot is pinned or recording, or
    /// a custom policy returns an invalid slot).
    pub fn insert(&mut self, key: K, graph: G::Graph) -> Result<Option<G::Graph>, G::Graph> {
        let evicted = if self.len() >= self.capacity {
            let Some(evicted) = self.evict_one() else {
                return Err(graph);
            };
            Some(evicted)
        } else {
            None
        };
        debug_assert!(self.len() < self.capacity);
        self.insert_idle(key, graph)?;
        Ok(evicted)
    }

    /// Checks out one idle instance of `key`, pinning its slot against eviction.
    pub fn checkout(&mut self, key: &K) -> Option<(usize, G::Graph)> {
        let bucket = self.by_key.get_mut(key)?;
        let slot = bucket
            .free
            .pop_front(&mut self.entries, |e| &mut e.key_link)?;
        bucket.in_use += 1;
        let unlinked = self
            .idle
            .unlink(&mut self.entries, slot, |e| &mut e.idle_link);
        debug_assert!(unlinked, "checked-out slot must unlink from idle list");
        self.policy.on_hit(slot, key);
        self.policy.on_pin(slot);
        let graph = self.entries.get_mut(slot)?.graph.take()?;
        Some((slot, graph))
    }

    /// Returns a checked-out instance to its stable slot and unpins it.
    ///
    /// Returns `Err(graph)` untouched if `slot` is vacant, out of bounds, or already idle.
    pub fn return_instance(&mut self, slot: usize, graph: G::Graph) -> Result<(), G::Graph> {
        let Some(entry) = self.entries.get_mut(slot) else {
            return Err(graph);
        };
        if entry.graph.is_some() {
            return Err(graph);
        }
        entry.graph = Some(graph);
        let key = entry.key;
        let pushed_idle = self
            .idle
            .push_back(&mut self.entries, slot, |e| &mut e.idle_link);
        debug_assert!(pushed_idle, "returned slot must link into idle list");
        if let Some(bucket) = self.by_key.get_mut(&key) {
            debug_assert!(bucket.in_use > 0);
            bucket.in_use -= 1;
            let pushed_key = bucket
                .free
                .push_back(&mut self.entries, slot, |e| &mut e.key_link);
            debug_assert!(pushed_key, "returned slot must link into key bucket");
        }
        self.policy.on_unpin(slot);
        Ok(())
    }

    /// Permanently removes a checked-out slot (the caller owns and drops its graph).
    ///
    /// Returns `false` untouched if `slot` is vacant, out of bounds, or currently idle.
    pub fn discard_instance(&mut self, slot: usize) -> bool {
        if !self.entries.get(slot).is_some_and(|e| e.graph.is_none()) {
            return false;
        }
        let entry = self
            .entries
            .remove(slot)
            .expect("checked-out slot must exist in slab");
        self.policy.on_remove(slot);
        if let Some(bucket) = self.by_key.get_mut(&entry.key) {
            debug_assert!(bucket.in_use > 0);
            bucket.in_use -= 1;
            if bucket.free.is_empty() && bucket.in_use == 0 {
                self.by_key.remove(&entry.key);
            }
        }
        true
    }

    /// Reserves capacity for an in-flight recording.
    ///
    /// Returns `None` if every slot is currently checked out or recording (or if a custom eviction
    /// policy yields no valid idle victim). Returns `Some(evicted)` on success; the caller must
    /// drop `evicted` outside any guard.
    pub fn reserve(&mut self) -> Option<Option<G::Graph>> {
        if self.len() < self.capacity {
            self.recording += 1;
            return Some(None);
        }
        let evicted = self.evict_one()?;
        self.recording += 1;
        Some(Some(evicted))
    }

    /// Fills a previously reserved slot with a newly recorded graph.
    ///
    /// Returns `Err(graph)` untouched if no reservation is active or the cache has no free slot.
    pub fn fill_reservation(&mut self, key: K, graph: G::Graph) -> Result<(), G::Graph> {
        if self.recording == 0 || self.entries.len() >= self.capacity {
            return Err(graph);
        }
        self.insert_idle(key, graph)?;
        self.recording -= 1;
        Ok(())
    }

    /// Releases a previously reserved slot without inserting a graph.
    ///
    /// Returns `false` if no reservation is active.
    pub fn cancel_reservation(&mut self) -> bool {
        if self.recording == 0 {
            return false;
        }
        self.recording -= 1;
        true
    }

    /// Removes every idle graph whose key `keep` refuses, pushing removed graphs onto `out`.
    ///
    /// Runs in a single `O(n)` pass without scratch allocations; a panic inside `keep` leaves the
    /// cache completely consistent.
    pub fn retain(&mut self, keep: impl Fn(&K) -> bool, out: &mut Vec<G::Graph>) -> usize {
        let mut cursor = self.idle.front();
        let mut removed = 0;
        while let Some(slot) = cursor
            && let Some(entry) = self.entries.get(slot)
        {
            cursor = entry.idle_link.next();
            if !keep(&entry.key)
                && let Some(graph) = self.remove_idle_slot(slot)
            {
                out.push(graph);
                removed += 1;
            }
        }
        removed
    }

    /// Collects distinct keys that currently have at least one idle instance.
    pub fn idle_keys(&self) -> Vec<K> {
        self.by_key
            .iter()
            .filter_map(|(&key, bucket)| (!bucket.free.is_empty()).then_some(key))
            .collect()
    }

    /// Removes every currently idle instance of `key`, pushing removed graphs onto `out`.
    pub fn drain_idle_key(&mut self, key: &K, out: &mut Vec<G::Graph>) {
        while let Some(slot) = self.by_key.get(key).and_then(|bucket| bucket.free.front())
            && let Some(graph) = self.remove_idle_slot(slot)
        {
            out.push(graph);
        }
    }
}

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/eviction.rs"]
mod tests;
