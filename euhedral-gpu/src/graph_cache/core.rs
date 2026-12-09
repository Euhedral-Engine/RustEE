//! Plain single-owner cache storage behind both `GraphCache` and `SharedGraphCache`.

use std::collections::HashMap;
use std::hash::Hash;

use euhedral_data_structures::collections::{ListHead, ListLink, Slab};

use crate::Gpu;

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

/// Unified plain graph-cache core behind both `GraphCache` and `SharedGraphCache`.
///
/// Every method that removes or evicts graphs returns them to the caller instead of dropping them
/// inside the core so `GraphCache` can defer drops on its stale list and `SharedGraphCache`
/// can drop graphs strictly outside its CAS guard.
pub(super) struct CacheCore<G: Gpu, K, E = LruEviction<K>> {
    pub(super) entries: Slab<Entry<G, K>>,
    pub(super) idle: ListHead,
    pub(super) by_key: HashMap<K, KeyBucket>,
    recording: usize,
    capacity: usize,
    pub(super) policy: E,
    pub(super) key_states: KeyStates<K>,
}

impl<G: Gpu, K: Copy + Eq + Hash> CacheCore<G, K, LruEviction<K>> {
    pub(super) fn new(capacity: usize) -> Self {
        let capacity = capacity.max(1);
        Self::with_policy(
            capacity,
            LruEviction::with_capacity(capacity),
            KeyStates::empty(),
        )
    }

    pub(super) fn with_key_tracking(capacity: usize, failed_age_out_uses: u64) -> Self {
        let capacity = capacity.max(1);
        Self::with_policy(
            capacity,
            LruEviction::with_capacity(capacity),
            KeyStates::new(capacity, failed_age_out_uses),
        )
    }
}

impl<G: Gpu, K: Copy + Eq + Hash, E: EvictionPolicy<K>> CacheCore<G, K, E> {
    pub(super) fn with_policy(capacity: usize, policy: E, key_states: KeyStates<K>) -> Self {
        let capacity = capacity.max(1);
        Self {
            entries: Slab::with_capacity(capacity),
            idle: ListHead::new(),
            by_key: HashMap::with_capacity(capacity),
            recording: 0,
            capacity,
            policy,
            key_states,
        }
    }

    pub(super) fn len(&self) -> usize {
        self.entries.len() + self.recording
    }

    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn contains(&self, key: &K) -> bool {
        self.by_key.contains_key(key)
    }

    pub(super) fn peek_free_slot(&self, key: &K) -> Option<usize> {
        self.by_key.get(key)?.free.front()
    }

    pub(super) fn graph_mut(&mut self, slot: usize) -> &mut G::Graph {
        self.entries[slot]
            .graph
            .as_mut()
            .expect("idle slot must hold a graph")
    }

    pub(super) fn note_hit(&mut self, slot: usize, key: &K) {
        self.policy.on_hit(slot, key);
    }

    fn unlink_idle_slot(&mut self, slot: usize) -> G::Graph {
        let unlinked = self
            .idle
            .unlink(&mut self.entries, slot, |e| &mut e.idle_link);
        debug_assert!(unlinked, "idle slot must unlink from idle list");
        let key = self.entries[slot].key;
        if let Some(bucket) = self.by_key.get_mut(&key) {
            let unlinked_key = bucket
                .free
                .unlink(&mut self.entries, slot, |e| &mut e.key_link);
            debug_assert!(unlinked_key, "idle slot must unlink from key bucket");
            if bucket.free.is_empty() && bucket.in_use == 0 {
                self.by_key.remove(&key);
            }
        }
        let entry = self
            .entries
            .remove(slot)
            .expect("idle slot must exist in slab");
        entry.graph.expect("idle slot must hold a graph")
    }

    fn remove_idle_slot(&mut self, slot: usize) -> G::Graph {
        self.policy.on_remove(slot);
        self.unlink_idle_slot(slot)
    }

    fn evict_one(&mut self) -> Option<G::Graph> {
        let slot = self.policy.evict_victim()?;
        Some(self.unlink_idle_slot(slot))
    }

    fn insert_idle(&mut self, key: K, graph: G::Graph) {
        let slot = self.entries.insert(Entry {
            key,
            graph: Some(graph),
            key_link: ListLink::new(),
            idle_link: ListLink::new(),
        });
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
    }

    /// Inserts a newly recorded graph for single-owner use, returning any evicted graph.
    pub(super) fn insert(&mut self, key: K, graph: G::Graph) -> Option<G::Graph> {
        let evicted = if self.len() >= self.capacity {
            self.evict_one()
        } else {
            None
        };
        debug_assert!(self.len() < self.capacity);
        self.insert_idle(key, graph);
        evicted
    }

    /// Checks out one idle instance of `key`, pinning its slot against eviction.
    pub(super) fn checkout(&mut self, key: &K) -> Option<(usize, G::Graph)> {
        let slot = {
            let bucket = self.by_key.get_mut(key)?;
            let slot = bucket
                .free
                .pop_front(&mut self.entries, |e| &mut e.key_link)?;
            bucket.in_use += 1;
            slot
        };
        let unlinked = self
            .idle
            .unlink(&mut self.entries, slot, |e| &mut e.idle_link);
        debug_assert!(unlinked, "checked-out slot must unlink from idle list");
        self.policy.on_hit(slot, key);
        self.policy.on_pin(slot);
        let graph = self.entries[slot]
            .graph
            .take()
            .expect("idle slot must hold a graph");
        Some((slot, graph))
    }

    /// Returns a checked-out instance to its stable slot and unpins it.
    pub(super) fn return_instance(&mut self, slot: usize, graph: G::Graph) {
        let key = {
            let entry = &mut self.entries[slot];
            debug_assert!(entry.graph.is_none(), "checked-out slot must be empty");
            entry.graph = Some(graph);
            entry.key
        };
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
    }

    /// Permanently removes a checked-out slot (the caller owns and drops its graph).
    pub(super) fn discard_instance(&mut self, slot: usize) {
        let entry = self
            .entries
            .remove(slot)
            .expect("checked-out slot must exist in slab");
        debug_assert!(entry.graph.is_none(), "discarded slot must be checked out");
        self.policy.on_remove(slot);
        if let Some(bucket) = self.by_key.get_mut(&entry.key) {
            debug_assert!(bucket.in_use > 0);
            bucket.in_use -= 1;
            if bucket.free.is_empty() && bucket.in_use == 0 {
                self.by_key.remove(&entry.key);
            }
        }
    }

    /// Reserves capacity for an in-flight recording.
    ///
    /// Returns `None` if every slot is currently checked out or recording. Returns `Some(evicted)`
    /// on success; the caller must drop `evicted` outside any guard.
    pub(super) fn reserve(&mut self) -> Option<Option<G::Graph>> {
        if self.len() < self.capacity {
            self.recording += 1;
            return Some(None);
        }
        let evicted = self.evict_one()?;
        self.recording += 1;
        Some(Some(evicted))
    }

    /// Fills a previously reserved slot with a newly recorded graph.
    pub(super) fn fill_reservation(&mut self, key: K, graph: G::Graph) {
        debug_assert!(self.recording > 0);
        self.recording -= 1;
        debug_assert!(self.len() < self.capacity);
        self.insert_idle(key, graph);
    }

    /// Releases a previously reserved slot without inserting a graph.
    pub(super) fn cancel_reservation(&mut self) {
        debug_assert!(self.recording > 0);
        self.recording -= 1;
    }

    /// Removes every idle graph whose key `keep` refuses, pushing removed graphs onto `out`.
    ///
    /// Runs in a single `O(n)` pass without scratch allocations; a panic inside `keep` leaves the
    /// cache completely consistent.
    pub(super) fn retain(&mut self, keep: impl Fn(&K) -> bool, out: &mut Vec<G::Graph>) -> usize {
        let mut cursor = self.idle.front();
        let mut removed = 0;
        while let Some(slot) = cursor {
            let (next, key) = {
                let entry = &self.entries[slot];
                (entry.idle_link.next(), entry.key)
            };
            if !keep(&key) {
                let graph = self.remove_idle_slot(slot);
                out.push(graph);
                removed += 1;
            }
            cursor = next;
        }
        removed
    }

    /// Collects distinct keys that currently have at least one idle instance.
    pub(super) fn idle_keys(&self) -> Vec<K> {
        self.by_key
            .iter()
            .filter_map(|(&key, bucket)| (!bucket.free.is_empty()).then_some(key))
            .collect()
    }

    /// Removes every currently idle instance of `key`, pushing removed graphs onto `out`.
    pub(super) fn drain_idle_key(&mut self, key: &K, out: &mut Vec<G::Graph>) {
        while let Some(slot) = self.by_key.get(key).and_then(|bucket| bucket.free.front()) {
            let graph = self.remove_idle_slot(slot);
            out.push(graph);
        }
    }
}

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/eviction.rs"]
mod tests;
