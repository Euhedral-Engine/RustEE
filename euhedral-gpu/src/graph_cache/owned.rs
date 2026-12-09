//! Single-owner graph cache for an owned lane (`&mut self`, not thread safe).

use std::fmt;
use std::hash::Hash;

use crate::{Gpu, GpuError, Graph, Sequence, Stream};

use super::core::CacheCore;
use super::{DEFAULT_GRAPHS, GraphBody, GraphStats, Ran};

/// One lane's graphs, by key.
///
/// Plain single-owner cache (`&mut self`, not thread safe). Evicts the least recently used graph
/// when at capacity, moving evicted and retained graphs to the stale list until
/// [`free_stale`](Self::free_stale) drops them.
pub struct GraphCache<G: Gpu, K> {
    core: CacheCore<G, K>,
    stale: Vec<G::Graph>,
    enabled: bool,
    stats: GraphStats,
}

impl<G: Gpu, K> fmt::Debug for GraphCache<G, K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GraphCache")
            .field("graphs", &self.core.entries.len())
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
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_GRAPHS)
    }

    /// A cache of at most `graphs` graphs (clamped to at least 1): at the bound, the least
    /// recently used graph moves to the stale list.
    pub fn with_capacity(graphs: usize) -> Self {
        let capacity = graphs.max(1);
        GraphCache {
            core: CacheCore::new(capacity),
            stale: Vec::with_capacity(capacity),
            enabled: true,
            stats: GraphStats::default(),
        }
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

    pub fn contains(&self, key: &K) -> bool {
        self.core.contains(key)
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
            let graph = self.core.graph_mut(slot);
            return match gpu.update(graph, |seq| seq.submit(0, |enq| body.enqueue(enq))) {
                Ok(()) => {
                    graph.replay(stream)?;
                    self.core.note_hit(slot, &key);
                    self.stats.replays = self.stats.replays.saturating_add(1);
                    Ok(Ran::Replayed)
                }
                Err(GpuError::ShapeChanged { .. }) => {
                    gpu.rerecord(graph, &mut [&mut *stream], |seq| {
                        seq.submit(0, |enq| body.enqueue(enq))
                    })?;
                    self.core.note_hit(slot, &key);
                    self.stats.rerecords = self.stats.rerecords.saturating_add(1);
                    Ok(Ran::Rerecorded)
                }
                Err(other) => Err(other),
            };
        }
        let graph = gpu.record(&mut [&mut *stream], |seq| {
            seq.submit(0, |enq| body.enqueue(enq))
        })?;
        if let Some(evicted) = self.core.insert(key, graph) {
            self.stale.push(evicted);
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
