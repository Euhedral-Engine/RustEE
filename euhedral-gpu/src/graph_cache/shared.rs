//! Concurrent graph cache for shared lanes (`&self`, thread safe, `Send + Sync`).

use std::cell::Cell;
use std::fmt;
use std::hash::Hash;
use std::sync::atomic::{AtomicBool, Ordering};

use euhedral_core::utils::spin_wait::await_while;
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard};
use euhedral_graph::Marker;

use crate::{Gpu, GpuError, Graph, GraphHold, Lane, Sequence, Stream};

use super::core::CacheCore;
use super::eviction::{EvictionPolicy, LruEviction};
use super::key_state::{FailedOutcome, KeyStates, MarkOutcome};
use super::{
    DEFAULT_FAILED_AGE_OUT_USES, DEFAULT_GRAPHS, GraphBody, GraphStats, MAX_FAILED_RECORDINGS, Ran,
};

#[inline]
fn claim_blocking<T>(cell: &ClaimCell<T>) -> ClaimGuard<'_, T> {
    loop {
        if let Some(guard) = cell.try_claim() {
            return guard;
        }
        await_while(|| cell.is_claimed());
    }
}

/// The shared lane type of a backend's streams.
type LaneOf<G> = <<G as Gpu>::Stream as Stream>::Lane;

struct SharedState<G: Gpu, K, E = LruEviction<K>> {
    core: CacheCore<G, K, E>,
    stats: GraphStats,
}

impl<G: Gpu, K, E> SharedState<G, K, E> {
    fn uses(&self) -> u64 {
        self.stats
            .replays
            .saturating_add(self.stats.records)
            .saturating_add(self.stats.rerecords)
            .saturating_add(self.stats.directs)
    }

    fn note_aged_out(&mut self, count: u64) {
        if count > 0 {
            self.stats.aged_out_unrecordable =
                self.stats.aged_out_unrecordable.saturating_add(count);
        }
    }

    fn apply_mark(&mut self, outcome: MarkOutcome) {
        self.note_aged_out(outcome.aged_out);
        if outcome.newly_unrecordable {
            self.stats.unrecordable_keys = self.stats.unrecordable_keys.saturating_add(1);
        }
    }

    fn apply_failed(&mut self, outcome: FailedOutcome) {
        self.note_aged_out(outcome.aged_out);
        if outcome.newly_unrecordable {
            self.stats.unrecordable_keys = self.stats.unrecordable_keys.saturating_add(1);
        }
    }
}

enum LookupOutcome<T> {
    Hit { slot: usize, graph: T },
    Direct,
    Record,
}

/// Checked-out graph instance: returns to its slot on drop unless consumed by `finish_*` or `discard`.
struct Lease<'a, G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> {
    cache: &'a SharedGraphCache<G, K, E>,
    slot: usize,
    graph: Option<G::Graph>,
}

impl<G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> Lease<'_, G, K, E> {
    fn get(&mut self) -> &mut G::Graph {
        self.graph
            .as_mut()
            .expect("active lease must hold its graph")
    }

    fn finish_replay(mut self) {
        let graph = self.graph.take().expect("active lease must hold its graph");
        let unreturned = {
            let mut guard = self.cache.acquire();
            let res = guard.core.return_instance(self.slot, graph);
            guard.stats.replays = guard.stats.replays.saturating_add(1);
            res.err()
        };
        debug_assert!(
            unreturned.is_none(),
            "active lease slot must be checked out"
        );
        // Drop strictly outside the CAS guard.
        drop(unreturned);
    }

    fn finish_rerecord(mut self, key: K) {
        let graph = self.graph.take().expect("active lease must hold its graph");
        let unreturned = {
            let mut guard = self.cache.acquire();
            let res = guard.core.return_instance(self.slot, graph);
            guard.core.key_states_mut().note_recorded(key);
            guard.stats.rerecords = guard.stats.rerecords.saturating_add(1);
            res.err()
        };
        debug_assert!(
            unreturned.is_none(),
            "active lease slot must be checked out"
        );
        // Drop strictly outside the CAS guard.
        drop(unreturned);
    }

    fn discard(mut self) {
        let graph = self.graph.take();
        {
            let mut guard = self.cache.acquire();
            let removed = guard.core.discard_instance(self.slot);
            debug_assert!(removed, "active lease slot must be checked out");
        }
        // Drop strictly outside the CAS guard.
        drop(graph);
    }

    fn discard_and_mark_unrecordable(mut self, key: K) {
        let graph = self.graph.take();
        {
            let mut guard = self.cache.acquire();
            let removed = guard.core.discard_instance(self.slot);
            debug_assert!(removed, "active lease slot must be checked out");
            let now = guard.uses().saturating_add(1);
            let outcome = guard.core.key_states_mut().mark_unrecordable(key, now);
            guard.apply_mark(outcome);
        }
        // Drop strictly outside the CAS guard.
        drop(graph);
    }

    fn finish_failed_rerecord(mut self, key: K, entered: bool) {
        let graph = self.graph.take().expect("active lease must hold its graph");
        let discarded = {
            let mut guard = self.cache.acquire();
            guard.stats.failed_rerecords = guard.stats.failed_rerecords.saturating_add(1);
            let now = guard.uses().saturating_add(1);
            let outcome = guard.core.key_states_mut().record_failure(key, now);
            guard.apply_failed(outcome);
            if entered {
                guard.stats.directs = guard.stats.directs.saturating_add(1);
            }
            if outcome.count >= MAX_FAILED_RECORDINGS {
                let removed = guard.core.discard_instance(self.slot);
                debug_assert!(removed, "active lease slot must be checked out");
                Some(graph)
            } else {
                let res = guard.core.return_instance(self.slot, graph);
                debug_assert!(res.is_ok(), "active lease slot must be checked out");
                res.err()
            }
        };
        // Drop strictly outside the CAS guard.
        drop(discarded);
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> Drop for Lease<'_, G, K, E> {
    fn drop(&mut self) {
        if let Some(graph) = self.graph.take() {
            let unreturned = {
                let mut guard = self.cache.acquire();
                guard.core.return_instance(self.slot, graph).err()
            };
            debug_assert!(
                unreturned.is_none(),
                "active lease slot must be checked out"
            );
            // Drop strictly outside the CAS guard.
            drop(unreturned);
        }
    }
}

/// In-flight recording reservation: cancels on drop unless consumed by `fill` or `cancel_with_failure`.
struct Reservation<'a, G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> {
    cache: &'a SharedGraphCache<G, K, E>,
    active: bool,
}

impl<G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> Reservation<'_, G, K, E> {
    fn fill(mut self, key: K, graph: G::Graph) {
        self.active = false;
        let unfilled = {
            let mut guard = self.cache.acquire();
            let res = guard.core.fill_reservation(key, graph);
            guard.core.key_states_mut().note_recorded(key);
            guard.stats.records = guard.stats.records.saturating_add(1);
            res.err()
        };
        debug_assert!(unfilled.is_none(), "active reservation must fill cleanly");
        // Drop strictly outside the CAS guard.
        drop(unfilled);
    }

    fn cancel_with_failure(mut self, key: K, entered: bool) {
        self.active = false;
        let mut guard = self.cache.acquire();
        let cancelled = guard.core.cancel_reservation();
        debug_assert!(cancelled, "active reservation must cancel cleanly");
        guard.stats.failed_records = guard.stats.failed_records.saturating_add(1);
        let now = guard.uses().saturating_add(1);
        let outcome = guard.core.key_states_mut().record_failure(key, now);
        guard.apply_failed(outcome);
        if entered {
            guard.stats.directs = guard.stats.directs.saturating_add(1);
        }
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> Drop
    for Reservation<'_, G, K, E>
{
    fn drop(&mut self) {
        if self.active {
            let mut guard = self.cache.acquire();
            let cancelled = guard.core.cancel_reservation();
            debug_assert!(cancelled, "active reservation must cancel cleanly");
        }
    }
}

/// Graphs by key for any number of workers running on shared lanes, through `&self`.
///
/// Thread safe (`Send + Sync`). Workers running the same key concurrently each use their own graph
/// instance without waiting for another worker's replay.
///
/// - **First sighting of a key**: runs directly. **Second sighting**: records the body while
///   running it for real. [`warm`](Self::warm) records immediately.
/// - **Hits**: take an idle instance of the key, update its arguments (unless
///   [`set_replay_as_recorded`](Self::set_replay_as_recorded) is enabled), replay it on the lane,
///   and return it to the cache once enqueued.
/// - **Capacity**: counts instances across all keys. A full cache evicts an idle instance chosen
///   by `E` ([`LruEviction`] by default); if every slot is currently checked out or recording, the
///   unit runs directly.
/// - **Capture failures**: a failed recording or re-record is not an error (the unit runs directly
///   and counts in [`GraphStats`]). After [`MAX_FAILED_RECORDINGS`] consecutive failures, or if a
///   body requests [`LaneStream::raw_stream`](crate::LaneStream::raw_stream), the key is marked
///   unrecordable until [`failed_age_out_uses`](Self::failed_age_out_uses) cache uses elapse.
/// - **Ordering and holds**: pass cross-lane waits to [`run_after`](Self::run_after) and retain the
///   caller's [`GraphHold`] until the device work retires. Run inside [`Lane::submit_marked`] so a
///   full marker ring refuses before any recording or replay.
pub struct SharedGraphCache<G: Gpu, K, E = LruEviction<K>> {
    state: ClaimCell<SharedState<G, K, E>>,
    capacity: usize,
    failed_age_out_uses: u64,
    enabled: AtomicBool,
    replay_as_recorded: AtomicBool,
}

impl<G: Gpu, K, E> fmt::Debug for SharedGraphCache<G, K, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SharedGraphCache")
            .field("capacity", &self.capacity)
            .field("failed_age_out_uses", &self.failed_age_out_uses)
            .finish_non_exhaustive()
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send> Default for SharedGraphCache<G, K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send> SharedGraphCache<G, K> {
    /// Creates a cache with capacity [`DEFAULT_GRAPHS`], [`DEFAULT_FAILED_AGE_OUT_USES`], and
    /// [`LruEviction`].
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_GRAPHS)
    }

    /// A cache of at most `instances` graph instances (all keys together) using [`LruEviction`],
    /// with failed-recording and unrecordable entries aging out after
    /// [`DEFAULT_FAILED_AGE_OUT_USES`] cache uses.
    pub fn with_capacity(instances: usize) -> Self {
        Self::with_capacity_and_age_out(instances, DEFAULT_FAILED_AGE_OUT_USES)
            .expect("default aging period is positive")
    }

    /// A cache of at most `instances` graph instances (clamped to at least 1) using [`LruEviction`]
    /// whose failed-recording and unrecordable entries age out after `failed_age_out_uses`
    /// completed uses of the cache.
    ///
    /// Refuses `failed_age_out_uses == 0` with [`GpuError::Invalid`].
    pub fn with_capacity_and_age_out(
        instances: usize,
        failed_age_out_uses: u64,
    ) -> Result<Self, GpuError> {
        let capacity = instances.max(1);
        Self::with_capacity_age_out_and_eviction(capacity, failed_age_out_uses, LruEviction::new())
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send, E: EvictionPolicy<K> + Send> SharedGraphCache<G, K, E> {
    /// Creates a cache with capacity [`DEFAULT_GRAPHS`], [`DEFAULT_FAILED_AGE_OUT_USES`], and a
    /// caller-supplied eviction `policy`.
    pub fn with_eviction(policy: E) -> Result<Self, GpuError> {
        Self::with_capacity_and_eviction(DEFAULT_GRAPHS, policy)
    }

    /// Creates a cache of at most `instances` graph instances (clamped to at least 1) with
    /// [`DEFAULT_FAILED_AGE_OUT_USES`] and a caller-supplied eviction `policy`.
    pub fn with_capacity_and_eviction(instances: usize, policy: E) -> Result<Self, GpuError> {
        Self::with_capacity_age_out_and_eviction(instances, DEFAULT_FAILED_AGE_OUT_USES, policy)
    }

    /// Creates a cache of at most `instances` graph instances (clamped to at least 1) whose
    /// failed-recording and unrecordable entries age out after `failed_age_out_uses` completed
    /// uses of the cache, using a caller-supplied eviction `policy`.
    ///
    /// Refuses `failed_age_out_uses == 0` with [`GpuError::Invalid`].
    pub fn with_capacity_age_out_and_eviction(
        instances: usize,
        failed_age_out_uses: u64,
        policy: E,
    ) -> Result<Self, GpuError> {
        if failed_age_out_uses == 0 {
            return Err(GpuError::Invalid(format!(
                "failed_age_out_uses must be at least 1, got {failed_age_out_uses}"
            )));
        }
        let capacity = instances.max(1);
        Ok(Self {
            state: ClaimCell::new(SharedState {
                core: CacheCore::with_policy(
                    capacity,
                    policy,
                    KeyStates::try_new(capacity, failed_age_out_uses).map_err(|_| {
                        GpuError::Invalid(format!(
                            "cannot reserve key states for {capacity} graphs"
                        ))
                    })?,
                )?,
                stats: GraphStats::default(),
            }),
            capacity,
            failed_age_out_uses,
            enabled: AtomicBool::new(true),
            replay_as_recorded: AtomicBool::new(false),
        })
    }

    #[inline]
    fn acquire(&self) -> ClaimGuard<'_, SharedState<G, K, E>> {
        claim_blocking(&self.state)
    }

    /// Turns caching off or on.
    pub fn set_enabled(&self, on: bool) {
        self.enabled.store(on, Ordering::Relaxed);
    }

    /// Makes a hit replay the recorded graph as it is, without running the body again as an update pass (off by
    /// default; the setting is atomic, so it may change while threads run, and a run reads it once, at its start).
    ///
    /// **What the caller promises by turning it on:**
    /// - The key covers every argument of the body (every buffer address, size and value of every launch) and its
    ///   shape, so two units of one key are the same launches with the same arguments.
    /// - The body does nothing outside its enqueues: no writes to host buffers, no errors that matter. A release build
    ///   never runs it on a hit, and a debug build runs it only through the comparing pass, so its other effects happen
    ///   or not by the build; a debug build cannot catch a violation of this.
    ///
    /// A hit then launches the instance's graph with the arguments it holds (the recording's, or those of the last
    /// update made while the option was off). A miss records as before. If the key forgets a field, a release build
    /// replays the wrong arguments silently; a build with debug assertions still runs the comparing pass on a hit and
    /// panics on a changed argument or shape, or on a body that now asks for a library stream, which names the key.
    pub fn set_replay_as_recorded(&self, on: bool) {
        self.replay_as_recorded.store(on, Ordering::Relaxed);
    }

    pub fn stats(&self) -> GraphStats {
        self.acquire().stats
    }

    /// The instances held, in use or not, and those being recorded.
    pub fn len(&self) -> usize {
        self.acquire().core.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The most instances the cache keeps.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Cache uses after which a failed-recording or unrecordable entry ages out.
    pub fn failed_age_out_uses(&self) -> u64 {
        self.failed_age_out_uses
    }

    /// Whether `key` has an instance (in use or not; one still being recorded does not count).
    pub fn contains(&self, key: &K) -> bool {
        self.acquire().core.contains(key)
    }

    /// Runs the sequence `body` on `lane` under `key`, adding what the work reads to `hold` (see the type's docs).
    pub fn run<B: GraphBody<G>>(
        &self,
        gpu: &G,
        lane: &LaneOf<G>,
        key: K,
        body: &mut B,
        hold: &mut GraphHold,
    ) -> Result<Ran, GpuError> {
        self.run_after(gpu, lane, &[], key, body, hold)
    }

    /// As [`run`](Self::run), ordered behind `waits` (the markers of the stage's predecessors on other lanes: a stage's
    /// `cx.waits`). A replay serializes `waits` and the graph launch exclusively on the lane through its
    /// [`SubmitGate`](crate::SubmitGate); any other way to run enqueues `waits` on the lane first.
    pub fn run_after<B: GraphBody<G>>(
        &self,
        gpu: &G,
        lane: &LaneOf<G>,
        waits: &[Marker],
        key: K,
        body: &mut B,
        hold: &mut GraphHold,
    ) -> Result<Ran, GpuError> {
        self.execute(gpu, lane, waits, key, body, hold, false)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "shared implementation behind run, run_after and warm"
    )]
    fn execute<B: GraphBody<G>>(
        &self,
        gpu: &G,
        lane: &LaneOf<G>,
        waits: &[Marker],
        key: K,
        body: &mut B,
        hold: &mut GraphHold,
        record_now: bool,
    ) -> Result<Ran, GpuError> {
        if !self.enabled.load(Ordering::Relaxed) {
            return self.direct(lane, waits, body, hold);
        }
        let lookup = {
            let mut guard = self.acquire();
            if let Some((slot, graph)) = guard.core.checkout(&key) {
                LookupOutcome::Hit { slot, graph }
            } else {
                let now = guard.uses();
                let see = guard.core.key_states_mut().see(key, now);
                guard.note_aged_out(see.aged_out);
                if see.unrecordable || (!see.seen && !record_now) {
                    LookupOutcome::Direct
                } else {
                    LookupOutcome::Record
                }
            }
        };
        match lookup {
            LookupOutcome::Hit { slot, graph } => {
                let lease = Lease {
                    cache: self,
                    slot,
                    graph: Some(graph),
                };
                self.run_hit(gpu, lane, waits, key, body, hold, lease)
            }
            LookupOutcome::Direct => self.direct(lane, waits, body, hold),
            LookupOutcome::Record => self.run_record(gpu, lane, waits, key, body, hold),
        }
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "hit execution path with checked-out lease"
    )]
    fn run_hit<B: GraphBody<G>>(
        &self,
        gpu: &G,
        lane: &LaneOf<G>,
        waits: &[Marker],
        key: K,
        body: &mut B,
        hold: &mut GraphHold,
        mut lease: Lease<'_, G, K, E>,
    ) -> Result<Ran, GpuError> {
        if self.replay_as_recorded.load(Ordering::Relaxed) {
            let graph = lease.get();
            if cfg!(debug_assertions) {
                let asked = Cell::new(false);
                let same = gpu.unchanged(graph, |seq| {
                    let done = seq.submit(0, |enq| body.enqueue(enq));
                    asked.set(seq.library_stream_requested());
                    done
                });
                let same = match same {
                    Ok(None) => {
                        asked.set(false);
                        gpu.update(graph, |seq| {
                            let done = seq.submit(0, |enq| body.enqueue(enq));
                            asked.set(seq.library_stream_requested());
                            done
                        })
                        .map(|()| Some(true))
                    }
                    other => other,
                };
                assert!(
                    !asked.get(),
                    "SharedGraphCache replay_as_recorded: a hit's body asks for a library stream, which a \
                     replay cannot make; the key does not cover that the body does library work"
                );
                match same {
                    Ok(Some(true) | None) => {}
                    Ok(Some(false)) => panic!(
                        "SharedGraphCache replay_as_recorded: a hit's body has other arguments than the \
                         recording; the key does not cover every argument"
                    ),
                    Err(GpuError::ShapeChanged { .. }) => panic!(
                        "SharedGraphCache replay_as_recorded: a hit's body has another shape than the \
                         recording; the key does not cover the shape"
                    ),
                    Err(other) => return Err(other),
                }
            }
            graph.replay_on(lane, waits, hold)?;
            lease.finish_replay();
            return Ok(Ran::Replayed);
        }

        let asked = Cell::new(false);
        let updated = gpu.update(lease.get(), |seq| {
            let done = seq.submit(0, |enq| body.enqueue(enq));
            asked.set(seq.library_stream_requested());
            done
        });
        if asked.get() {
            lease.discard_and_mark_unrecordable(key);
            return self.direct(lane, waits, body, hold);
        }
        match updated {
            Ok(()) => {
                lease.get().replay_on(lane, waits, hold)?;
                lease.finish_replay();
                Ok(Ran::Replayed)
            }
            Err(GpuError::ShapeChanged { .. }) => {
                wait_all(lane, waits)?;
                let unrecordable = {
                    let mut guard = self.acquire();
                    let now = guard.uses();
                    let (unrec, aged) = guard.core.key_states_mut().check_unrecordable(key, now);
                    guard.note_aged_out(aged);
                    unrec
                };
                if unrecordable {
                    lease.discard();
                    return self.direct(lane, &[], body, hold);
                }
                let (entered, body_error) = (Cell::new(false), Cell::new(false));
                let again = gpu.rerecord_on(lease.get(), &[lane], hold, |seq| {
                    entered.set(true);
                    let done = seq.submit(0, |enq| body.enqueue(enq));
                    body_error.set(done.is_err());
                    done
                });
                match again {
                    Ok(_) => {
                        lease.finish_rerecord(key);
                        Ok(Ran::Rerecorded)
                    }
                    Err(GpuError::Capture(_)) if !body_error.get() => {
                        let ran_body = entered.get();
                        lease.finish_failed_rerecord(key, ran_body);
                        if ran_body {
                            Ok(Ran::Direct)
                        } else {
                            self.direct(lane, &[], body, hold)
                        }
                    }
                    Err(other) => Err(other),
                }
            }
            Err(other) => Err(other),
        }
    }

    fn run_record<B: GraphBody<G>>(
        &self,
        gpu: &G,
        lane: &LaneOf<G>,
        waits: &[Marker],
        key: K,
        body: &mut B,
        hold: &mut GraphHold,
    ) -> Result<Ran, GpuError> {
        let asked = Cell::new(false);
        gpu.fingerprint(1, |seq| {
            let done = seq.submit(0, |enq| body.enqueue(enq));
            asked.set(seq.library_stream_requested());
            done
        })?;
        if asked.get() {
            self.mark_unrecordable(key);
            return self.direct(lane, waits, body, hold);
        }
        let reserved = {
            let mut guard = self.acquire();
            guard.core.reserve()
        };
        let Some(evicted) = reserved else {
            return self.direct(lane, waits, body, hold);
        };
        // Arm the reservation before dropping the evicted graph so an unwind in Drop still cancels.
        let reservation = Reservation {
            cache: self,
            active: true,
        };
        drop(evicted);

        wait_all(lane, waits)?;
        let (entered, body_error) = (Cell::new(false), Cell::new(false));
        let recorded = gpu.record_on(&[lane], hold, |seq| {
            entered.set(true);
            let done = seq.submit(0, |enq| body.enqueue(enq));
            body_error.set(done.is_err());
            done
        });
        match recorded {
            Ok(graph) => {
                reservation.fill(key, graph);
                Ok(Ran::Recorded)
            }
            Err(GpuError::Capture(_)) if !body_error.get() => {
                let ran_body = entered.get();
                reservation.cancel_with_failure(key, ran_body);
                if ran_body {
                    Ok(Ran::Direct)
                } else {
                    self.direct(lane, &[], body, hold)
                }
            }
            Err(other) => Err(other),
        }
    }

    fn mark_unrecordable(&self, key: K) {
        let mut guard = self.acquire();
        let now = guard.uses().saturating_add(1);
        let outcome = guard.core.key_states_mut().mark_unrecordable(key, now);
        guard.apply_mark(outcome);
    }

    /// The body as direct launches on the lane, after `waits`.
    fn direct<B: GraphBody<G>>(
        &self,
        lane: &LaneOf<G>,
        waits: &[Marker],
        body: &mut B,
        hold: &mut GraphHold,
    ) -> Result<Ran, GpuError> {
        wait_all(lane, waits)?;
        lane.submit_held(hold, |enq| body.enqueue(enq))?;
        let mut guard = self.acquire();
        guard.stats.directs = guard.stats.directs.saturating_add(1);
        Ok(Ran::Direct)
    }

    /// A warm-up: records an instance of `key` (running the body for real, on units nobody reads) unless it has one, and
    /// replays nothing.
    pub fn warm<B: GraphBody<G>>(
        &self,
        gpu: &G,
        lane: &LaneOf<G>,
        key: K,
        body: &mut B,
        hold: &mut GraphHold,
    ) -> Result<Ran, GpuError> {
        if self.enabled.load(Ordering::Relaxed) && self.contains(&key) {
            return Ok(Ran::Present);
        }
        self.execute(gpu, lane, &[], key, body, hold, true)
    }

    /// Drops the free instances whose key `keep` refuses (an old shape, a released prepare); instances in use stay for
    /// the next call. Returns how many went.
    pub fn retain(&self, keep: impl Fn(&K) -> bool) -> usize {
        let keys = {
            let guard = self.acquire();
            guard.core.idle_keys()
        };
        let rejected: Vec<K> = keys.into_iter().filter(|k| !keep(k)).collect();
        if rejected.is_empty() {
            return 0;
        }
        // Declared before the guard so dropped graphs always drop strictly outside the guard.
        let mut dropped = Vec::new();
        {
            let mut guard = self.acquire();
            for key in rejected {
                guard.core.drain_idle_key(&key, &mut dropped);
            }
        }
        let count = dropped.len();
        drop(dropped);
        count
    }
}

/// Orders the lane behind `waits` (the markers of other lanes), on the lane itself.
fn wait_all<L: Lane>(lane: &L, waits: &[Marker]) -> Result<(), GpuError> {
    for marker in waits {
        lane.await_marker(*marker)?;
    }
    Ok(())
}

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/shared/support.rs"]
mod test_support;

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/shared/basic.rs"]
mod basic_tests;

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/shared/replay.rs"]
mod replay_tests;

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/shared/failures.rs"]
mod failure_tests;

#[cfg(all(test, feature = "fake"))]
#[path = "../../tests/unit/graph_cache/shared/concurrency.rs"]
mod concurrency_tests;
