//! Single-owner graph cache for an owned lane (`&mut self`, not thread safe).

use std::fmt;
use std::hash::Hash;

use crate::{Gpu, GpuError, Graph, Sequence, Stream};

use super::core::CacheCore;
use super::eviction::{EvictionPolicy, LruEviction};
use super::key_state::KeyStates;
use super::{DEFAULT_GRAPHS, GraphBody, GraphStats, Ran};

/// One lane's graphs, by key.
///
/// Plain single-owner cache (`&mut self`, not thread safe). Evicts using `E` ([`LruEviction`] by
/// default) when at capacity, moving evicted and retained graphs to the stale list until
/// [`free_stale`](Self::free_stale) drops them.
pub struct GraphCache<G: Gpu, K, E = LruEviction<K>> {
    core: CacheCore<G, K, E>,
    stale: Vec<G::Graph>,
    enabled: bool,
    stats: GraphStats,
}

impl<G: Gpu, K, E> fmt::Debug for GraphCache<G, K, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GraphCache")
            .field("graphs", &self.core.len())
            .field("capacity", &self.core.capacity())
            .field("stale", &self.stale.len())
            .field("stats", &self.stats)
            .finish_non_exhaustive()
    }
}

impl<G: Gpu, K: Copy + Eq + Hash> Default for GraphCache<G, K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<G: Gpu, K: Copy + Eq + Hash> GraphCache<G, K> {
    /// Creates a cache with capacity [`DEFAULT_GRAPHS`] and [`LruEviction`].
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_GRAPHS)
    }

    /// A cache of at most `graphs` graphs (clamped to at least 1) using [`LruEviction`]: at the
    /// bound, the least recently used graph moves to the stale list.
    pub fn with_capacity(graphs: usize) -> Self {
        let capacity = graphs.max(1);
        Self::with_capacity_and_eviction(capacity, LruEviction::new())
            .expect("graph cache capacity must fit")
    }
}

impl<G: Gpu, K: Copy + Eq + Hash, E: EvictionPolicy<K>> GraphCache<G, K, E> {
    /// Creates a cache with capacity [`DEFAULT_GRAPHS`] and a caller-supplied eviction `policy`.
    pub fn with_eviction(policy: E) -> Result<Self, GpuError> {
        Self::with_capacity_and_eviction(DEFAULT_GRAPHS, policy)
    }

    /// Creates a cache of at most `graphs` graphs (clamped to at least 1) with a caller-supplied
    /// eviction `policy`.
    pub fn with_capacity_and_eviction(graphs: usize, policy: E) -> Result<Self, GpuError> {
        let capacity = graphs.max(1);
        let mut stale = Vec::new();
        stale.try_reserve(capacity).map_err(|_| {
            GpuError::Invalid(format!("cannot reserve {capacity} stale graph slots"))
        })?;
        Ok(GraphCache {
            core: CacheCore::with_policy(capacity, policy, KeyStates::empty())?,
            stale,
            enabled: true,
            stats: GraphStats::default(),
        })
    }

    /// Turns caching off or on (to compare a sequence's direct launches with its graph).
    pub fn set_enabled(&mut self, on: bool) {
        self.enabled = on;
    }

    pub fn stats(&self) -> GraphStats {
        self.stats
    }

    /// The graphs held.
    pub fn len(&self) -> usize {
        self.core.len()
    }

    pub fn is_empty(&self) -> bool {
        self.core.is_empty()
    }

    /// The most graphs the cache keeps (clamped to at least 1 at construction).
    pub fn capacity(&self) -> usize {
        self.core.capacity()
    }

    pub fn contains(&self, key: &K) -> bool {
        self.core.contains(key)
    }

    /// Returns a shared reference to the cache's eviction policy.
    pub fn eviction(&self) -> &E {
        self.core.policy()
    }

    /// Returns a mutable reference to the cache's eviction policy.
    ///
    /// Callers must preserve the slot-tracking invariants established by the cache.
    pub fn eviction_mut(&mut self) -> &mut E {
        self.core.policy_mut()
    }

    /// Runs the sequence `body` on `stream` under `key`.
    pub fn run<B: GraphBody<G>>(
        &mut self,
        gpu: &G,
        stream: &mut G::Stream,
        key: K,
        body: &mut B,
    ) -> Result<Ran, GpuError> {
        if !self.enabled {
            stream.submit(|enq| body.enqueue(enq))?;
            self.stats.directs = self.stats.directs.saturating_add(1);
            return Ok(Ran::Direct);
        }
        if let Some(slot) = self.core.peek_free_slot(&key) {
            let graph = self
                .core
                .graph_mut(slot)
                .expect("idle slot must hold a graph");
            return match gpu.update(graph, |seq| seq.submit(0, |enq| body.enqueue(enq))) {
                Ok(()) => {
                    graph.replay(stream)?;
                    let noted = self.core.note_hit(slot);
                    debug_assert!(noted, "idle slot must still be live");
                    self.stats.replays = self.stats.replays.saturating_add(1);
                    Ok(Ran::Replayed)
                }
                Err(GpuError::ShapeChanged { .. }) => {
                    gpu.rerecord(graph, &mut [&mut *stream], |seq| {
                        seq.submit(0, |enq| body.enqueue(enq))
                    })?;
                    let noted = self.core.note_hit(slot);
                    debug_assert!(noted, "idle slot must still be live");
                    self.stats.rerecords = self.stats.rerecords.saturating_add(1);
                    Ok(Ran::Rerecorded)
                }
                Err(other) => Err(other),
            };
        }
        let graph = gpu.record(&mut [&mut *stream], |seq| {
            seq.submit(0, |enq| body.enqueue(enq))
        })?;
        match self.core.insert(key, graph) {
            Ok(Some(evicted)) => self.stale.push(evicted),
            Ok(None) => {}
            Err(uninserted) => self.stale.push(uninserted),
        }
        self.stats.records = self.stats.records.saturating_add(1);
        Ok(Ran::Recorded)
    }

    /// A warm-up: records `key` (running the body for real, on units nobody reads) unless it is recorded already, and replays
    /// nothing.
    pub fn warm<B: GraphBody<G>>(
        &mut self,
        gpu: &G,
        stream: &mut G::Stream,
        key: K,
        body: &mut B,
    ) -> Result<Ran, GpuError> {
        if self.enabled && self.contains(&key) {
            return Ok(Ran::Present);
        }
        self.run(gpu, stream, key, body)
    }

    /// Moves the graphs whose key `keep` refuses to the stale list in a single `O(n)` pass.
    pub fn retain(&mut self, keep: impl Fn(&K) -> bool) {
        self.core.retain(keep, &mut self.stale);
    }

    /// Drops the stale graphs; returns how many. Call it from the continuation of the retirement armed after the lane's last
    /// replay.
    pub fn free_stale(&mut self) -> usize {
        let n = self.stale.len();
        self.stale.clear();
        n
    }

    /// Graphs waiting to be freed.
    pub fn stale(&self) -> usize {
        self.stale.len()
    }
}

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/owned.rs"]
mod tests;
