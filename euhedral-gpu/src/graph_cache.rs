//! Recorded-graph caches keyed by caller-defined keys.
//!
//! - [`GraphCache`]: single-owner cache for an owned lane (`&mut self`, not thread safe).
//! - [`SharedGraphCache`]: concurrent cache for shared lanes (`&self`, thread safe, `Send + Sync`).
//!
//! A recurring sequence of launches and copies is described once via [`GraphBody`]. A cache hit updates the recorded
//! graph with the unit's arguments and replays it; a miss records the sequence while running it for real; a changed
//! shape re-records it.

use std::cell::{Cell, UnsafeCell};
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::hash::Hash;
use std::hint::spin_loop;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, Ordering};

use euhedral_data_structures::collections::{ListHead, ListLink, Slab};
use euhedral_graph::Marker;

use crate::{Enqueue, Gpu, GpuError, Graph, GraphHold, Lane, Sequence, Stream};

/// The enqueue body of a recurring sequence: the same code serves a direct run, a recording and an update.
pub trait GraphBody<G: Gpu> {
    /// Enqueues the sequence's operations on `enq`, in order, with this unit's arguments.
    fn enqueue<E: Enqueue<Kernel = G::Kernel>>(&mut self, enq: &mut E) -> Result<(), GpuError>;
}

/// How a unit ran.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ran {
    /// A recorded graph took the arguments and replayed.
    Replayed,
    /// No graph yet: the body ran for real and was recorded.
    Recorded,
    /// The body's shape changed: it ran for real and the graph was recorded again.
    Rerecorded,
    /// The body ran as direct launches, exactly once: caching is off, the key is not recorded yet or is unrecordable, or a
    /// recording or re-record of it failed. A failed recording is counted in [`GraphStats`] and is not an error.
    Direct,
    /// A warm-up found the key recorded already and did nothing.
    Present,
}

/// What the cache counted.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GraphStats {
    pub replays: u64,
    pub records: u64,
    pub rerecords: u64,
    pub directs: u64,
    /// Re-records that failed (the unit still ran, as direct launches); counted by a shared cache only.
    pub failed_rerecords: u64,
    /// First recordings that failed (the unit still ran, as direct launches); a shared cache's only.
    pub failed_records: u64,
    /// Keys marked unrecordable: a key whose recordings failed [`MAX_FAILED_RECORDINGS`] times, or whose body asked for the
    /// library stream; a shared cache's only.
    pub unrecordable_keys: u64,
    /// Unrecordable marks that aged out after the cache's aging period, freeing their slots and giving those keys a fresh set
    /// of recording attempts; a shared cache's only.
    pub aged_out_unrecordable: u64,
}

/// The most graphs a cache keeps by default.
pub const DEFAULT_GRAPHS: usize = 128;

/// Consecutive failed recordings or re-records of a key after which it is marked unrecordable.
///
/// One transient capture refusal does not cost a key its replay; a key that keeps failing stops paying for captures
/// that run its work and are discarded.
pub const MAX_FAILED_RECORDINGS: u64 = 3;
const _: () = assert!(MAX_FAILED_RECORDINGS >= 1 && MAX_FAILED_RECORDINGS <= u8::MAX as u64);

/// Default number of cache uses after which a failed-recording or unrecordable entry in [`SharedGraphCache`] ages out.
///
/// Callers that want a shorter or longer aging period pass it to [`SharedGraphCache::with_capacity_and_age_out`].
pub const DEFAULT_FAILED_AGE_OUT_USES: u64 = 1024;
const _: () = assert!(DEFAULT_FAILED_AGE_OUT_USES >= 1);

/// Eviction policy seam for [`CacheCore`]. All methods run under exclusive `&mut self` access.
trait EvictionPolicy<K> {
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
struct LruEviction<K> {
    links: Vec<ListLink>,
    order: ListHead,
    _key: PhantomData<fn(&K)>,
}

impl<K> LruEviction<K> {
    fn with_capacity(capacity: usize) -> Self {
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

/// Per-key sighting and capture-failure metadata for [`SharedGraphCache`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KeyState {
    Seen(u64),
    Failed { count: u8, at: u64 },
    Unrecordable { at: u64 },
}

#[derive(Clone, Copy)]
struct SeeOutcome {
    seen: bool,
    unrecordable: bool,
    aged_out: u64,
}

#[derive(Clone, Copy)]
struct FailedOutcome {
    count: u64,
    newly_unrecordable: bool,
    aged_out: u64,
}

#[derive(Clone, Copy)]
struct MarkOutcome {
    newly_unrecordable: bool,
    aged_out: u64,
}

/// Bounded plain tracking of first sightings, consecutive capture failures, and unrecordable marks.
///
/// Plain `Seen` entries are evicted in FIFO order within `seen_limit` and never evict `Failed` or
/// `Unrecordable` entries. Failed/unrecordable entries are bounded by `failed_limit` and age out
/// after `age_out_uses` cache uses.
struct KeyStates<K> {
    states: HashMap<K, KeyState>,
    seen_order: VecDeque<(K, u64)>,
    next_seen_seq: u64,
    seen_count: usize,
    failed_count: usize,
    seen_limit: usize,
    failed_limit: usize,
    age_out_uses: u64,
}

impl<K: Copy + Eq + Hash> KeyStates<K> {
    fn empty() -> Self {
        Self {
            states: HashMap::new(),
            seen_order: VecDeque::new(),
            next_seen_seq: 0,
            seen_count: 0,
            failed_count: 0,
            seen_limit: 0,
            failed_limit: 0,
            age_out_uses: DEFAULT_FAILED_AGE_OUT_USES,
        }
    }

    fn new(capacity: usize, age_out_uses: u64) -> Self {
        debug_assert!(age_out_uses >= 1, "age_out_uses must be positive");
        let limit = capacity.saturating_mul(4).max(8);
        Self {
            states: HashMap::with_capacity(limit),
            seen_order: VecDeque::with_capacity(limit),
            next_seen_seq: 0,
            seen_count: 0,
            failed_count: 0,
            seen_limit: limit,
            failed_limit: limit,
            age_out_uses,
        }
    }

    fn is_expired(&self, at: u64, now: u64) -> bool {
        now.saturating_sub(at) >= self.age_out_uses
    }

    fn insert_seen(&mut self, key: K) {
        if self.seen_limit == 0 {
            return;
        }
        debug_assert!(
            !matches!(self.states.get(&key), Some(KeyState::Seen(_))),
            "insert_seen called for a key already in Seen state"
        );
        while self.seen_count >= self.seen_limit {
            let Some((oldest, seq)) = self.seen_order.pop_front() else {
                break;
            };
            if matches!(self.states.get(&oldest), Some(KeyState::Seen(g)) if *g == seq) {
                self.states.remove(&oldest);
                self.seen_count -= 1;
            }
        }
        // Compact stale entries left behind by state transitions so the queue stays bounded.
        if self.seen_order.len() >= self.seen_limit.saturating_mul(2) {
            self.seen_order.retain(
                |(k, seq)| matches!(self.states.get(k), Some(KeyState::Seen(g)) if g == seq),
            );
        }
        let seq = self.next_seen_seq;
        self.next_seen_seq = self.next_seen_seq.wrapping_add(1);
        self.states.insert(key, KeyState::Seen(seq));
        self.seen_order.push_back((key, seq));
        self.seen_count += 1;
    }

    fn sweep_expired(&mut self, now: u64) -> u64 {
        let mut aged_out = 0u64;
        let mut removed = 0usize;
        let age_out_uses = self.age_out_uses;
        self.states.retain(|_, state| match *state {
            KeyState::Seen(_) => true,
            KeyState::Failed { at, .. } if now.saturating_sub(at) >= age_out_uses => {
                removed += 1;
                false
            }
            KeyState::Unrecordable { at } if now.saturating_sub(at) >= age_out_uses => {
                removed += 1;
                aged_out += 1;
                false
            }
            KeyState::Failed { .. } | KeyState::Unrecordable { .. } => true,
        });
        self.failed_count -= removed;
        aged_out
    }

    fn see(&mut self, key: K, now: u64) -> SeeOutcome {
        match self.states.get(&key).copied() {
            None => {
                self.insert_seen(key);
                SeeOutcome {
                    seen: false,
                    unrecordable: false,
                    aged_out: 0,
                }
            }
            Some(KeyState::Seen(_)) => SeeOutcome {
                seen: true,
                unrecordable: false,
                aged_out: 0,
            },
            Some(KeyState::Failed { at, .. }) => {
                if self.is_expired(at, now) {
                    self.states.remove(&key);
                    self.failed_count -= 1;
                    self.insert_seen(key);
                }
                SeeOutcome {
                    seen: true,
                    unrecordable: false,
                    aged_out: 0,
                }
            }
            Some(KeyState::Unrecordable { at }) => {
                if self.is_expired(at, now) {
                    self.states.remove(&key);
                    self.failed_count -= 1;
                    self.insert_seen(key);
                    SeeOutcome {
                        seen: true,
                        unrecordable: false,
                        aged_out: 1,
                    }
                } else {
                    SeeOutcome {
                        seen: true,
                        unrecordable: true,
                        aged_out: 0,
                    }
                }
            }
        }
    }

    fn check_unrecordable(&mut self, key: K, now: u64) -> (bool, u64) {
        match self.states.get(&key).copied() {
            Some(KeyState::Unrecordable { at }) => {
                if self.is_expired(at, now) {
                    self.states.remove(&key);
                    self.failed_count -= 1;
                    self.insert_seen(key);
                    (false, 1)
                } else {
                    (true, 0)
                }
            }
            Some(KeyState::Failed { at, .. }) if self.is_expired(at, now) => {
                self.states.remove(&key);
                self.failed_count -= 1;
                self.insert_seen(key);
                (false, 0)
            }
            _ => (false, 0),
        }
    }

    fn record_failure(&mut self, key: K, now: u64) -> FailedOutcome {
        match self.states.get(&key).copied() {
            Some(KeyState::Unrecordable { at }) => {
                if !self.is_expired(at, now) {
                    return FailedOutcome {
                        count: MAX_FAILED_RECORDINGS,
                        newly_unrecordable: false,
                        aged_out: 0,
                    };
                }
                let newly = 1 == MAX_FAILED_RECORDINGS;
                let next_state = if newly {
                    KeyState::Unrecordable { at: now }
                } else {
                    KeyState::Failed { count: 1, at: now }
                };
                self.states.insert(key, next_state);
                FailedOutcome {
                    count: 1,
                    newly_unrecordable: newly,
                    aged_out: 1,
                }
            }
            Some(KeyState::Failed { count, at }) => {
                let next_count = if self.is_expired(at, now) {
                    1
                } else {
                    u64::from(count)
                        .saturating_add(1)
                        .min(MAX_FAILED_RECORDINGS)
                };
                let newly = next_count >= MAX_FAILED_RECORDINGS;
                let next_state = if newly {
                    KeyState::Unrecordable { at: now }
                } else {
                    KeyState::Failed {
                        count: next_count as u8,
                        at: now,
                    }
                };
                self.states.insert(key, next_state);
                FailedOutcome {
                    count: next_count,
                    newly_unrecordable: newly,
                    aged_out: 0,
                }
            }
            prev @ (Some(KeyState::Seen(_)) | None) => {
                let mut aged_out = 0;
                if self.failed_count >= self.failed_limit {
                    aged_out = self.sweep_expired(now);
                    if self.failed_count >= self.failed_limit {
                        return FailedOutcome {
                            count: MAX_FAILED_RECORDINGS,
                            newly_unrecordable: false,
                            aged_out,
                        };
                    }
                }
                if matches!(prev, Some(KeyState::Seen(_))) {
                    self.seen_count -= 1;
                }
                self.failed_count += 1;
                let newly = 1 == MAX_FAILED_RECORDINGS;
                let next_state = if newly {
                    KeyState::Unrecordable { at: now }
                } else {
                    KeyState::Failed { count: 1, at: now }
                };
                self.states.insert(key, next_state);
                FailedOutcome {
                    count: 1,
                    newly_unrecordable: newly,
                    aged_out,
                }
            }
        }
    }

    fn mark_unrecordable(&mut self, key: K, now: u64) -> MarkOutcome {
        match self.states.get(&key).copied() {
            Some(KeyState::Unrecordable { at }) => {
                if !self.is_expired(at, now) {
                    return MarkOutcome {
                        newly_unrecordable: false,
                        aged_out: 0,
                    };
                }
                self.states.insert(key, KeyState::Unrecordable { at: now });
                MarkOutcome {
                    newly_unrecordable: true,
                    aged_out: 1,
                }
            }
            Some(KeyState::Failed { .. }) => {
                self.states.insert(key, KeyState::Unrecordable { at: now });
                MarkOutcome {
                    newly_unrecordable: true,
                    aged_out: 0,
                }
            }
            prev @ (Some(KeyState::Seen(_)) | None) => {
                let mut aged_out = 0;
                if self.failed_count >= self.failed_limit {
                    aged_out = self.sweep_expired(now);
                    if self.failed_count >= self.failed_limit {
                        // Prefer reclaiming a transient failure over a live unrecordable entry.
                        let victim = self
                            .states
                            .iter()
                            .filter_map(|(&k, &s)| match s {
                                KeyState::Failed { at, .. } => Some((0u8, at, k)),
                                KeyState::Unrecordable { at } => Some((1u8, at, k)),
                                KeyState::Seen(_) => None,
                            })
                            .min_by_key(|&(tier, at, _)| (tier, at))
                            .map(|(_, _, k)| k);
                        if let Some(v) = victim {
                            self.states.remove(&v);
                            self.failed_count -= 1;
                        }
                    }
                }
                if matches!(prev, Some(KeyState::Seen(_))) {
                    self.seen_count -= 1;
                }
                self.failed_count += 1;
                self.states.insert(key, KeyState::Unrecordable { at: now });
                MarkOutcome {
                    newly_unrecordable: true,
                    aged_out,
                }
            }
        }
    }

    fn note_recorded(&mut self, key: K) {
        if matches!(self.states.get(&key), Some(KeyState::Failed { .. })) {
            self.states.remove(&key);
            self.failed_count -= 1;
            self.insert_seen(key);
        } else if !self.states.contains_key(&key) {
            self.insert_seen(key);
        }
    }
}

struct Entry<G: Gpu, K> {
    key: K,
    /// `None` while checked out so the slot index stays stable across checkout and return.
    graph: Option<G::Graph>,
    /// Link inside `KeyBucket::free` while idle.
    key_link: ListLink,
    /// Link inside `CacheCore::idle` while idle.
    idle_link: ListLink,
}

#[derive(Default)]
struct KeyBucket {
    free: ListHead,
    in_use: usize,
}

/// Unified plain graph-cache core behind both [`GraphCache`] and [`SharedGraphCache`].
///
/// Every method that removes or evicts graphs returns them to the caller instead of dropping them
/// inside the core so [`GraphCache`] can defer drops on its stale list and [`SharedGraphCache`]
/// can drop graphs strictly outside its CAS guard.
struct CacheCore<G: Gpu, K, E = LruEviction<K>> {
    entries: Slab<Entry<G, K>>,
    idle: ListHead,
    by_key: HashMap<K, KeyBucket>,
    recording: usize,
    capacity: usize,
    policy: E,
    key_states: KeyStates<K>,
}

impl<G: Gpu, K: Copy + Eq + Hash> CacheCore<G, K, LruEviction<K>> {
    fn new(capacity: usize) -> Self {
        let capacity = capacity.max(1);
        Self::with_policy(
            capacity,
            LruEviction::with_capacity(capacity),
            KeyStates::empty(),
        )
    }

    fn with_key_tracking(capacity: usize, failed_age_out_uses: u64) -> Self {
        let capacity = capacity.max(1);
        Self::with_policy(
            capacity,
            LruEviction::with_capacity(capacity),
            KeyStates::new(capacity, failed_age_out_uses),
        )
    }
}

impl<G: Gpu, K: Copy + Eq + Hash, E: EvictionPolicy<K>> CacheCore<G, K, E> {
    fn with_policy(capacity: usize, policy: E, key_states: KeyStates<K>) -> Self {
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

    fn len(&self) -> usize {
        self.entries.len() + self.recording
    }

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn contains(&self, key: &K) -> bool {
        self.by_key.contains_key(key)
    }

    fn peek_free_slot(&self, key: &K) -> Option<usize> {
        self.by_key.get(key)?.free.front()
    }

    fn graph_mut(&mut self, slot: usize) -> &mut G::Graph {
        self.entries[slot]
            .graph
            .as_mut()
            .expect("idle slot must hold a graph")
    }

    fn note_hit(&mut self, slot: usize, key: &K) {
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
    fn insert(&mut self, key: K, graph: G::Graph) -> Option<G::Graph> {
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
    fn checkout(&mut self, key: &K) -> Option<(usize, G::Graph)> {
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
    fn return_instance(&mut self, slot: usize, graph: G::Graph) {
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
    fn discard_instance(&mut self, slot: usize) {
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
    fn reserve(&mut self) -> Option<Option<G::Graph>> {
        if self.len() < self.capacity {
            self.recording += 1;
            return Some(None);
        }
        let evicted = self.evict_one()?;
        self.recording += 1;
        Some(Some(evicted))
    }

    /// Fills a previously reserved slot with a newly recorded graph.
    fn fill_reservation(&mut self, key: K, graph: G::Graph) {
        debug_assert!(self.recording > 0);
        self.recording -= 1;
        debug_assert!(self.len() < self.capacity);
        self.insert_idle(key, graph);
    }

    /// Releases a previously reserved slot without inserting a graph.
    fn cancel_reservation(&mut self) {
        debug_assert!(self.recording > 0);
        self.recording -= 1;
    }

    /// Removes every idle graph whose key `keep` refuses, pushing removed graphs onto `out`.
    ///
    /// Runs in a single `O(n)` pass without scratch allocations; a panic inside `keep` leaves the
    /// cache completely consistent.
    fn retain(&mut self, keep: impl Fn(&K) -> bool, out: &mut Vec<G::Graph>) -> usize {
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
    fn idle_keys(&self) -> Vec<K> {
        self.by_key
            .iter()
            .filter_map(|(&key, bucket)| (!bucket.free.is_empty()).then_some(key))
            .collect()
    }

    /// Removes every currently idle instance of `key`, pushing removed graphs onto `out`.
    fn drain_idle_key(&mut self, key: &K, out: &mut Vec<G::Graph>) {
        while let Some(slot) = self.by_key.get(key).and_then(|bucket| bucket.free.front()) {
            let graph = self.remove_idle_slot(slot);
            out.push(graph);
        }
    }
}

/// One lane's graphs, by key.
///
/// Plain single-owner cache (`&mut self`, not thread safe). Evicts the least recently used graph
/// when at capacity, moving evicted and retained graphs to the stale list until [`free_stale`](Self::free_stale)
/// drops them.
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

/// The shared lane type of a backend's streams.
type LaneOf<G> = <<G as Gpu>::Stream as Stream>::Lane;

/// Short-hold CAS guard around in-memory cache state; never held across device calls or graph drops.
struct SpinCell<T> {
    held: AtomicBool,
    value: UnsafeCell<T>,
}

// SAFETY: `SpinCell` enforces exclusive access via `held` with Acquire/Release ordering;
// `T: Send` is required because `T` is mutated from multiple threads.
unsafe impl<T: Send> Sync for SpinCell<T> {}

struct SpinGuard<'a, T> {
    cell: &'a SpinCell<T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> SpinCell<T> {
    fn new(value: T) -> Self {
        Self {
            held: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    #[inline]
    fn acquire(&self) -> SpinGuard<'_, T> {
        while self
            .held
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            while self.held.load(Ordering::Relaxed) {
                #[allow(
                    clippy::disallowed_methods,
                    reason = "JAVA-BACKOFF: short CAS guard around in-memory cache map and LRU operations"
                )]
                spin_loop();
            }
        }
        SpinGuard {
            cell: self,
            _not_send: PhantomData,
        }
    }
}

impl<T> Deref for SpinGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: `SpinGuard` holds `cell.held == true`, granting exclusive access to `cell.value`.
        unsafe { &*self.cell.value.get() }
    }
}

impl<T> DerefMut for SpinGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: `SpinGuard` holds `cell.held == true`, granting exclusive access to `cell.value`.
        unsafe { &mut *self.cell.value.get() }
    }
}

impl<T> Drop for SpinGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.cell.held.store(false, Ordering::Release);
    }
}

struct SharedState<G: Gpu, K> {
    core: CacheCore<G, K>,
    stats: GraphStats,
}

impl<G: Gpu, K> SharedState<G, K> {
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
struct Lease<'a, G: Gpu, K: Copy + Eq + Hash + Send> {
    cache: &'a SharedGraphCache<G, K>,
    slot: usize,
    graph: Option<G::Graph>,
}

impl<G: Gpu, K: Copy + Eq + Hash + Send> Lease<'_, G, K> {
    fn get(&mut self) -> &mut G::Graph {
        self.graph
            .as_mut()
            .expect("active lease must hold its graph")
    }

    fn finish_replay(mut self) {
        let graph = self.graph.take().expect("active lease must hold its graph");
        let mut guard = self.cache.state.acquire();
        guard.core.return_instance(self.slot, graph);
        guard.stats.replays = guard.stats.replays.saturating_add(1);
    }

    fn finish_rerecord(mut self, key: K) {
        let graph = self.graph.take().expect("active lease must hold its graph");
        let mut guard = self.cache.state.acquire();
        guard.core.return_instance(self.slot, graph);
        guard.core.key_states.note_recorded(key);
        guard.stats.rerecords = guard.stats.rerecords.saturating_add(1);
    }

    fn discard(mut self) {
        let graph = self.graph.take();
        {
            let mut guard = self.cache.state.acquire();
            guard.core.discard_instance(self.slot);
        }
        // Drop strictly outside the CAS guard.
        drop(graph);
    }

    fn discard_and_mark_unrecordable(mut self, key: K) {
        let graph = self.graph.take();
        {
            let mut guard = self.cache.state.acquire();
            guard.core.discard_instance(self.slot);
            let now = guard.uses().saturating_add(1);
            let outcome = guard.core.key_states.mark_unrecordable(key, now);
            guard.apply_mark(outcome);
        }
        // Drop strictly outside the CAS guard.
        drop(graph);
    }

    fn finish_failed_rerecord(mut self, key: K, entered: bool) {
        let graph = self.graph.take().expect("active lease must hold its graph");
        let discarded = {
            let mut guard = self.cache.state.acquire();
            guard.stats.failed_rerecords = guard.stats.failed_rerecords.saturating_add(1);
            let now = guard.uses().saturating_add(1);
            let outcome = guard.core.key_states.record_failure(key, now);
            guard.apply_failed(outcome);
            if entered {
                guard.stats.directs = guard.stats.directs.saturating_add(1);
            }
            if outcome.count >= MAX_FAILED_RECORDINGS {
                guard.core.discard_instance(self.slot);
                Some(graph)
            } else {
                guard.core.return_instance(self.slot, graph);
                None
            }
        };
        // Drop strictly outside the CAS guard.
        drop(discarded);
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send> Drop for Lease<'_, G, K> {
    fn drop(&mut self) {
        if let Some(graph) = self.graph.take() {
            let mut guard = self.cache.state.acquire();
            guard.core.return_instance(self.slot, graph);
        }
    }
}

/// In-flight recording reservation: cancels on drop unless consumed by `fill` or `cancel_with_failure`.
struct Reservation<'a, G: Gpu, K: Copy + Eq + Hash + Send> {
    cache: &'a SharedGraphCache<G, K>,
    active: bool,
}

impl<G: Gpu, K: Copy + Eq + Hash + Send> Reservation<'_, G, K> {
    fn fill(mut self, key: K, graph: G::Graph) {
        self.active = false;
        let mut guard = self.cache.state.acquire();
        guard.core.fill_reservation(key, graph);
        guard.core.key_states.note_recorded(key);
        guard.stats.records = guard.stats.records.saturating_add(1);
    }

    fn cancel_with_failure(mut self, key: K, entered: bool) {
        self.active = false;
        let mut guard = self.cache.state.acquire();
        guard.core.cancel_reservation();
        guard.stats.failed_records = guard.stats.failed_records.saturating_add(1);
        let now = guard.uses().saturating_add(1);
        let outcome = guard.core.key_states.record_failure(key, now);
        guard.apply_failed(outcome);
        if entered {
            guard.stats.directs = guard.stats.directs.saturating_add(1);
        }
    }
}

impl<G: Gpu, K: Copy + Eq + Hash + Send> Drop for Reservation<'_, G, K> {
    fn drop(&mut self) {
        if self.active {
            let mut guard = self.cache.state.acquire();
            guard.core.cancel_reservation();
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
/// - **Capacity**: counts instances across all keys. A full cache evicts the globally least
///   recently used idle instance; if every slot is currently checked out or recording, the unit
///   runs directly.
/// - **Capture failures**: a failed recording or re-record is not an error (the unit runs directly
///   and counts in [`GraphStats`]). After [`MAX_FAILED_RECORDINGS`] consecutive failures, or if a
///   body requests [`LaneStream::raw_stream`](crate::LaneStream::raw_stream), the key is marked
///   unrecordable until [`failed_age_out_uses`](Self::failed_age_out_uses) cache uses elapse.
/// - **Ordering and holds**: pass cross-lane waits to [`run_after`](Self::run_after) and retain the
///   caller's [`GraphHold`] until the device work retires. Run inside [`Lane::submit_marked`] so a
///   full marker ring refuses before any recording or replay.
pub struct SharedGraphCache<G: Gpu, K> {
    state: SpinCell<SharedState<G, K>>,
    capacity: usize,
    failed_age_out_uses: u64,
    enabled: AtomicBool,
    replay_as_recorded: AtomicBool,
}

impl<G: Gpu, K> fmt::Debug for SharedGraphCache<G, K> {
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
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_GRAPHS)
    }

    /// A cache of at most `instances` graph instances (all keys together), with failed-recording and unrecordable entries
    /// aging out after [`DEFAULT_FAILED_AGE_OUT_USES`] cache uses.
    pub fn with_capacity(instances: usize) -> Self {
        Self::with_capacity_and_age_out(instances, DEFAULT_FAILED_AGE_OUT_USES)
            .expect("default aging period is positive")
    }

    /// A cache of at most `instances` graph instances (clamped to at least 1) whose failed-recording and unrecordable
    /// entries age out after `failed_age_out_uses` completed uses of the cache.
    ///
    /// Refuses `failed_age_out_uses == 0` with [`GpuError::Invalid`].
    pub fn with_capacity_and_age_out(
        instances: usize,
        failed_age_out_uses: u64,
    ) -> Result<Self, GpuError> {
        if failed_age_out_uses == 0 {
            return Err(GpuError::Invalid(format!(
                "failed_age_out_uses must be at least 1, got {failed_age_out_uses}"
            )));
        }
        let capacity = instances.max(1);
        Ok(Self {
            state: SpinCell::new(SharedState {
                core: CacheCore::with_key_tracking(capacity, failed_age_out_uses),
                stats: GraphStats::default(),
            }),
            capacity,
            failed_age_out_uses,
            enabled: AtomicBool::new(true),
            replay_as_recorded: AtomicBool::new(false),
        })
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
        self.state.acquire().stats
    }

    /// The instances held, in use or not, and those being recorded.
    pub fn len(&self) -> usize {
        self.state.acquire().core.len()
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
        self.state.acquire().core.contains(key)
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
    /// `cx.waits`). A replay makes them on its private stream; any other way to run makes them on the lane first.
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
            let mut guard = self.state.acquire();
            if let Some((slot, graph)) = guard.core.checkout(&key) {
                LookupOutcome::Hit { slot, graph }
            } else {
                let now = guard.uses();
                let see = guard.core.key_states.see(key, now);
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
        mut lease: Lease<'_, G, K>,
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
                    let mut guard = self.state.acquire();
                    let now = guard.uses();
                    let (unrec, aged) = guard.core.key_states.check_unrecordable(key, now);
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
            let mut guard = self.state.acquire();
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
        let mut guard = self.state.acquire();
        let now = guard.uses().saturating_add(1);
        let outcome = guard.core.key_states.mark_unrecordable(key, now);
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
        let mut guard = self.state.acquire();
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
            let guard = self.state.acquire();
            guard.core.idle_keys()
        };
        let rejected: Vec<K> = keys.into_iter().filter(|k| !keep(k)).collect();
        if rejected.is_empty() {
            return 0;
        }
        // Declared before the guard so dropped graphs always drop strictly outside the guard.
        let mut dropped = Vec::new();
        {
            let mut guard = self.state.acquire();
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
#[path = "../tests/unit/graph_cache.rs"]
mod tests;

/// The shared cache over the fake device: instances by key, taken by checkout, the hold of what the work reads.
#[cfg(all(test, feature = "fake"))]
#[path = "../tests/unit/graph_cache/shared_tests.rs"]
mod shared_tests;
