//! A lane's cache of recorded graphs: the same sequence of operations run for each unit of work, recorded once and updated and
//! replayed after. [`GraphCache`] is an owned lane's (one owner, `&mut`); [`SharedGraphCache`] is the cache of shared lanes,
//! for any number of workers through `&self`.
//!
//! A lane that runs the same short sequence of launches for each unit of work (a stage of several kernels) records it as a graph the
//! first time and replays it after, giving each replay the unit's own arguments. The cache is one lane's: a graph is replayed with
//! `&mut`, so the lane that owns a graph owns its executable and nothing is locked. A graph that several lanes need is one graph
//! per lane. Keep the cache in the lane's state next to its submitter and call [`GraphCache::run`] from the lane's items (a
//! lane context's `parts()` lends both).
//!
//! - **A hit**: the body runs as an *update pass* (it touches no device: launch *n* of the pass gives launch *n* of the graph its
//!   arguments, per node) and the graph is replayed on the lane's stream. An update does not touch a replay in flight.
//! - **A miss** (a new key): the body runs for real, once, and is recorded; the driver instantiates and uploads the executable.
//! - **A changed shape** (the body under a known key no longer matches the recording's fingerprint): the body runs for real and
//!   the graph is recorded again, in place when the driver can update the executable, else as a new one.
//! - **A warm-up** ([`GraphCache::warm`]) only records: it runs the body for real on units nobody reads, ahead of the first
//!   unit, so no unit pays the instantiation. A key already recorded is left as it is.
//! - **Drops**: [`GraphCache::retain`] moves the graphs whose key went stale to a list, and [`GraphCache::free_stale`] drops it. A
//!   lane calls it from the continuation of the retirement armed after its last replay, when nothing of the stale graphs is in
//!   flight (a driver frees an executable once its launches end, so the drop finds nothing to wait for either way).
//!
//! The body is one piece of code for all three passes (direct, record, update): it enqueues through [`Enqueue`], so its launches
//! line up one to one with the recording.

use std::collections::HashMap;
use std::fmt;
use std::hash::Hash;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering, fence};

use euhedral_data_structures::collections::{ListHead, ListLink, Slab};
use euhedral_graph::Marker;

use crate::instances::{InstancePool, tag_of};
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

struct Entry<G: Gpu, K> {
    key: K,
    graph: G::Graph,
    link: ListLink,
}

/// One lane's graphs, by key.
///
/// Lookup, hit replay, and FIFO eviction at capacity run in `O(1)` time via a preallocated `HashMap`, [`Slab`], and
/// intrusive [`ListHead`]; [`retain`](Self::retain) runs in a single `O(n)` pass without allocating a scratch buffer
/// (and without growing the preallocated stale list while `stale() + dropped <= capacity`).
pub struct GraphCache<G: Gpu, K> {
    index: HashMap<K, usize>,
    entries: Slab<Entry<G, K>>,
    order: ListHead,
    stale: Vec<G::Graph>,
    enabled: bool,
    capacity: usize,
    stats: GraphStats,
}

impl<G: Gpu, K> fmt::Debug for GraphCache<G, K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GraphCache")
            .field("graphs", &self.entries.len())
            .field("stale", &self.stale.len())
            .field("stats", &self.stats)
            .finish_non_exhaustive()
    }
}

/// The most graphs a cache keeps by default.
pub const DEFAULT_GRAPHS: usize = 128;

impl<G: Gpu, K: Copy + Eq + Hash> Default for GraphCache<G, K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<G: Gpu, K: Copy + Eq + Hash> GraphCache<G, K> {
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_GRAPHS)
    }

    /// A cache of at most `graphs` graphs (clamped to at least 1): at the bound, the oldest graph goes to the stale
    /// list for the next one. The backing tables are sized for `capacity`, so a lane that stays within the bound
    /// allocates nothing on hits after its graphs are recorded.
    pub fn with_capacity(graphs: usize) -> Self {
        let capacity = graphs.max(1);
        GraphCache {
            index: HashMap::with_capacity(capacity),
            entries: Slab::with_capacity(capacity),
            order: ListHead::new(),
            stale: Vec::with_capacity(capacity),
            enabled: true,
            capacity,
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
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn contains(&self, key: &K) -> bool {
        self.index.contains_key(key)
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
            self.stats.directs += 1;
            return Ok(Ran::Direct);
        }
        if let Some(&slot) = self.index.get(&key) {
            let entry = &mut self.entries[slot];
            return match gpu.update(&mut entry.graph, |seq| {
                seq.submit(0, |enq| body.enqueue(enq))
            }) {
                Ok(()) => {
                    entry.graph.replay(stream)?;
                    self.stats.replays += 1;
                    Ok(Ran::Replayed)
                }
                Err(GpuError::ShapeChanged { .. }) => {
                    // The body is not the recorded sequence any more: record it again (in place when the driver can).
                    gpu.rerecord(&mut entry.graph, &mut [&mut *stream], |seq| {
                        seq.submit(0, |enq| body.enqueue(enq))
                    })?;
                    self.stats.rerecords += 1;
                    Ok(Ran::Rerecorded)
                }
                Err(other) => Err(other),
            };
        }
        let graph = gpu.record(&mut [&mut *stream], |seq| {
            seq.submit(0, |enq| body.enqueue(enq))
        })?;
        if self.entries.len() >= self.capacity {
            // A bound, not a policy: the oldest graph goes (it is the least likely to be the next unit's).
            let oldest = self
                .order
                .pop_front(&mut self.entries, |e| &mut e.link)
                .expect("full cache must have a front entry");
            let old = self
                .entries
                .remove(oldest)
                .expect("front entry must exist in slab");
            let removed = self.index.remove(&old.key);
            debug_assert_eq!(removed, Some(oldest));
            self.stale.push(old.graph);
        }
        let slot = self.entries.insert(Entry {
            key,
            graph,
            link: ListLink::new(),
        });
        let pushed = self
            .order
            .push_back(&mut self.entries, slot, |e| &mut e.link);
        debug_assert!(pushed, "newly inserted slab slot must push to order list");
        let prev = self.index.insert(key, slot);
        debug_assert!(prev.is_none(), "miss key must not already be indexed");
        self.stats.records += 1;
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

    /// Moves the graphs whose key `keep` refuses to the stale list (an old shape, a released prepare) in a single `O(n)`
    /// pass without allocating a scratch buffer (and without growing `stale` while `stale() + dropped <= capacity`).
    pub fn retain(&mut self, keep: impl Fn(&K) -> bool) {
        let mut cursor = self.order.front();
        while let Some(slot) = cursor {
            let (next, key) = {
                let entry = &self.entries[slot];
                (entry.link.next(), entry.key)
            };
            if !keep(&key) {
                let unlinked = self.order.unlink(&mut self.entries, slot, |e| &mut e.link);
                debug_assert!(unlinked, "slot walked from order list must unlink");
                let removed = self.index.remove(&key);
                debug_assert_eq!(removed, Some(slot));
                let old = self
                    .entries
                    .remove(slot)
                    .expect("slot walked from order list must exist in slab");
                self.stale.push(old.graph);
            }
            cursor = next;
        }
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

/// What a run remembers of a key besides its instances: whether it was seen, and whether recording it failed.
const SEEN: u64 = 1;
const UNRECORDABLE: u64 = 2;

/// The consecutive failed recordings or re-records of a key after which it is unrecordable. One transient refusal by the driver (another thread's work
/// in the context can invalidate a capture) does not cost the key its replay; a key that keeps failing stops paying for
/// recordings that run its work and are thrown away. At most 3: a key's count shares the three state bits (`61..64`) of
/// `FailedSlot::word` with the empty and claiming states.
pub const MAX_FAILED_RECORDINGS: u64 = 3;
const _: () = assert!(MAX_FAILED_RECORDINGS >= 1 && MAX_FAILED_RECORDINGS <= 3);

/// Default number of cache uses after which a failed-recording or unrecordable entry in [`SharedGraphCache`] ages out.
///
/// Callers that want a shorter or longer aging period pass it to [`SharedGraphCache::with_capacity_and_age_out`].
pub const DEFAULT_FAILED_AGE_OUT_USES: u64 = 1024;
const _: () = assert!(DEFAULT_FAILED_AGE_OUT_USES >= 1);

/// Bit layout of `FailedSlot::word`:
/// `[state: 3 bits (61..64) | tag: 61 bits (0..61)]`.
///
/// States:
/// - `0`: empty
/// - `1..=2`: consecutive failed recordings (`< MAX_FAILED_RECORDINGS`)
/// - `3`: unrecordable (`MAX_FAILED_RECORDINGS`)
/// - `4`: claiming (tentative insert while verifying uniqueness across the probe window)
const STATE_SHIFT: u32 = 61;
const SLOT_TAG_MASK: u64 = (1 << STATE_SHIFT) - 1;
const TAG_62_MASK: u64 = (1 << 62) - 1;

const STATE_EMPTY: u64 = 0;
const STATE_UNRECORDABLE: u64 = MAX_FAILED_RECORDINGS;
const STATE_CLAIMING: u64 = 4;

const _: () = assert!(STATE_UNRECORDABLE < STATE_CLAIMING && STATE_CLAIMING <= 7);

/// Bounded reader retry limit for [`FailedSlot::read_bounded`]. Keeps hot-path reads non-blocking
/// if a writer is preempted mid-update while immediately retrying a concurrently completed transition.
const MAX_READ_RETRIES: usize = 8;

/// Consecutive scans a writer tolerates the same `STATE_CLAIMING` sequence before canceling a
/// preempted claimer so updates remain lock-free without canceling an active verification scan.
const STUCK_CLAIM_SCANS: usize = 64;

const fn fold_tag(tag: u64) -> u64 {
    (tag ^ (tag >> STATE_SHIFT)) & SLOT_TAG_MASK
}

const fn state_of(word: u64) -> u64 {
    word >> STATE_SHIFT
}

const fn tag_of_word(word: u64) -> u64 {
    word & SLOT_TAG_MASK
}

const fn pack_word(state: u64, slot_tag: u64) -> u64 {
    (state << STATE_SHIFT) | (slot_tag & SLOT_TAG_MASK)
}

/// Consistent snapshot of a settled [`FailedSlot`].
#[derive(Clone, Copy)]
struct SlotSnapshot {
    seq: u64,
    word: u64,
    stamp: u64,
}

/// One slot in the failed-recordings and unrecordable table.
///
/// A 64-bit seqlock (`seq`) pairs `word` and `stamp` atomically without locks or generation wraparound:
/// - Even `seq`: settled state where `word` and `stamp` belong to the same write.
/// - Odd `seq`: writer-owned transient state; the thread that won `seq.compare_exchange(s, s + 1)`
///   exclusively owns `word` and `stamp` for two non-panicking stores and publishes `s + 2`.
///
/// # Memory-ordering proof
/// - **Writers (`try_update`):** claim ownership with `seq.compare_exchange(s, s + 1, Acquire, Relaxed)`
///   (synchronizing with the prior writer's `SeqCst` publish of `s`), issue `fence(Release)`, store
///   `word` and `stamp` (`Relaxed`), and publish `seq.store(s + 2, SeqCst)`. Only the CAS winner writes
///   `word`/`stamp`, and the 64-bit monotonic `seq` never wraps across slot reuse cycles, so a preempted
///   writer from any earlier epoch fails the CAS and can never overwrite a later epoch's `stamp`.
/// - **Readers (`read_bounded`):** load `s1 = seq.load(load_ord)` (synchronizing with the writer's
///   `SeqCst` release store of `s1`, so `word` and `stamp` cannot be older than `s1`), load `word` and
///   `stamp` (`Relaxed`), issue `fence(Acquire)`, and load `s2 = seq.load(Relaxed)`. If either `word` or
///   `stamp` observed a store from `s1 + 1` or later, that writer's `fence(Release)` synchronizes with
///   the reader's `fence(Acquire)`, ordering the writer's `seq` transition to `s1 + 1` before `s2` and
///   forcing `s2 != s1`. Thus even `s1 == s2` proves `(word, stamp)` is an atomic snapshot of epoch `s1`.
/// - **Non-blocking:** `read_bounded` makes at most `MAX_READ_RETRIES` reads without waiting or spinning
///   and returns `None` if a writer is still mid-transition.
struct FailedSlot {
    seq: AtomicU64,
    word: AtomicU64,
    stamp: AtomicU64,
}

impl FailedSlot {
    fn empty() -> Self {
        Self {
            seq: AtomicU64::new(0),
            word: AtomicU64::new(0),
            stamp: AtomicU64::new(0),
        }
    }

    fn read_bounded(&self, load_ord: Ordering, max_retries: usize) -> Option<SlotSnapshot> {
        self.read_bounded_with_hook(load_ord, max_retries, |_| {})
    }

    fn read_bounded_with_hook(
        &self,
        load_ord: Ordering,
        max_retries: usize,
        mut on_after_word: impl FnMut(u64),
    ) -> Option<SlotSnapshot> {
        for _ in 0..max_retries {
            let s1 = self.seq.load(load_ord);
            if s1 & 1 != 0 {
                continue;
            }
            let word = self.word.load(Ordering::Relaxed);
            on_after_word(word);
            let stamp = self.stamp.load(Ordering::Relaxed);
            fence(Ordering::Acquire);
            let s2 = self.seq.load(Ordering::Relaxed);
            if s1 == s2 {
                return Some(SlotSnapshot {
                    seq: s1,
                    word,
                    stamp,
                });
            }
        }
        None
    }

    /// Atomically transitions a settled slot from `expected_seq` to `(new_word, new_stamp)`,
    /// returning the published even sequence number on success.
    ///
    /// The final `SeqCst` store establishes Dekker-style store-load visibility with the verification
    /// `SeqCst` probe scan in [`Sightings::try_claim_and_promote`] so concurrent claims at
    /// different probe steps always observe each other.
    fn try_update(&self, expected_seq: u64, new_word: u64, new_stamp: u64) -> Option<u64> {
        debug_assert!(expected_seq & 1 == 0, "expected_seq must be even");
        self.seq
            .compare_exchange(
                expected_seq,
                expected_seq + 1,
                Ordering::Acquire,
                Ordering::Relaxed,
            )
            .ok()?;
        fence(Ordering::Release);
        self.word.store(new_word, Ordering::Relaxed);
        self.stamp.store(new_stamp, Ordering::Relaxed);
        let next_seq = expected_seq + 2;
        self.seq.store(next_seq, Ordering::SeqCst);
        Some(next_seq)
    }
}

/// Outcome of the claim-verify-promote insert in [`Sightings::try_claim_and_promote`].
enum ClaimResult {
    Promoted { aged_out: u64 },
    Retry { aged_out: u64 },
}

/// Tracks repeated sightings of the same `STATE_CLAIMING` sequence and cancels a preempted claimer
/// after [`STUCK_CLAIM_SCANS`] scans so writers stay lock-free.
fn track_stuck_claim(
    stuck: &mut Option<(usize, u64, usize)>,
    slot: &FailedSlot,
    idx: usize,
    seq: u64,
) {
    if let Some((prev_idx, prev_seq, seen)) = *stuck
        && prev_idx == idx
        && prev_seq == seq
    {
        if seen >= STUCK_CLAIM_SCANS {
            let _ = slot.try_update(seq, 0, 0);
            *stuck = None;
        } else {
            *stuck = Some((idx, seq, seen + 1));
        }
    } else {
        *stuck = Some((idx, seq, 1));
    }
}

/// Result of recording a failed capture in [`Sightings`].
struct FailedOutcome {
    count: u64,
    newly_unrecordable: bool,
    aged_out: u64,
}

/// Result of marking a key unrecordable in [`Sightings`].
struct MarkOutcome {
    newly_unrecordable: bool,
    aged_out: u64,
}

/// Java's per-key sightings (`Capture.sightings`, `Capture.unrecordable`) in fixed lock-free tables: a key is recorded on
/// its second sighting, a key whose recordings failed [`MAX_FAILED_RECORDINGS`] times in a row is not recorded again until
/// its entry ages out, and one that asked for the library stream is marked unrecordable at once. The sightings table is
/// separate from the failed-recordings table, so a crowd of ordinary sightings never forgets an unrecordable mark. Entries
/// in the failed-recordings table age out after `age_out_uses` uses of the cache, and cleared or expired slots are reused
/// across keys so the table does not permanently fill.
struct Sightings {
    seen: Box<[AtomicU64]>,
    failed: Box<[FailedSlot]>,
    age_out_uses: u64,
}

impl Sightings {
    const PROBES: usize = 8;

    fn new(slots: usize, age_out_uses: u64) -> Self {
        debug_assert!(age_out_uses >= 1, "age_out_uses must be positive");
        let n = slots
            .max(Self::PROBES)
            .checked_next_power_of_two()
            .unwrap_or(1usize << (usize::BITS - 1));
        Self {
            seen: (0..n).map(|_| AtomicU64::new(0)).collect(),
            failed: (0..n).map(|_| FailedSlot::empty()).collect(),
            age_out_uses,
        }
    }

    fn age_out_uses(&self) -> u64 {
        self.age_out_uses
    }

    fn is_expired(&self, word: u64, stamp: u64, now: u64) -> bool {
        let state = state_of(word);
        if state == STATE_EMPTY || state == STATE_CLAIMING {
            return false;
        }
        now.saturating_sub(stamp) >= self.age_out_uses
    }

    /// Whether `tag` is in `table`; with `insert`, it is put in an empty slot of its probe if it was not, and at its first
    /// probe (forgetting what was there) when the probe is full.
    fn find(table: &[AtomicU64], tag: u64, insert: bool) -> bool {
        let mask = table.len() - 1;
        let start = (tag as usize) & mask;
        for step in 0..Self::PROBES {
            let slot = &table[(start + step) & mask];
            let mut seen = slot.load(Ordering::Relaxed);
            if seen == 0 && insert {
                match slot.compare_exchange(0, tag + 1, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => return false,
                    Err(now) => seen = now,
                }
            }
            if seen == tag + 1 {
                return true;
            }
        }
        if insert {
            table[start].store(tag + 1, Ordering::Relaxed);
        }
        false
    }

    /// Inserts a new entry for `key_tag` at `my_step` using a claim-verify-promote `STATE_CLAIMING` protocol so
    /// `key_tag` can never settle in two slots of its probe window simultaneously:
    /// 1. Publish `STATE_CLAIMING(key_tag)` at `my_step` (`SeqCst`).
    /// 2. Scan all other slots in `0..PROBES` with `SeqCst`: retract on any live `key_tag`, any
    ///    lower-step `STATE_CLAIMING(key_tag)`, or any mid-write slot; cancel any higher-step
    ///    `STATE_CLAIMING(key_tag)`; clear any expired duplicate of `key_tag`.
    /// 3. Promote `my_step` from `STATE_CLAIMING(key_tag)` to `target_state`.
    fn try_claim_and_promote(
        &self,
        start: usize,
        my_step: usize,
        expected: SlotSnapshot,
        key_tag: u64,
        target_state: u64,
        now: u64,
    ) -> ClaimResult {
        let table = &self.failed;
        let mask = table.len() - 1;
        let my_idx = (start + my_step) & mask;
        let my_slot = &table[my_idx];

        let claiming_word = pack_word(STATE_CLAIMING, key_tag);
        let Some(my_seq) = my_slot.try_update(expected.seq, claiming_word, now) else {
            return ClaimResult::Retry { aged_out: 0 };
        };
        // Overwriting an expired unrecordable entry ages it out once right here; no later reader
        // can observe the overwritten epoch again.
        let mut aged_out = u64::from(
            state_of(expected.word) == STATE_UNRECORDABLE
                && self.is_expired(expected.word, expected.stamp, now),
        );

        for other_step in 0..Self::PROBES {
            if other_step == my_step {
                continue;
            }
            let other_idx = (start + other_step) & mask;
            let other_slot = &table[other_idx];
            let conflict = loop {
                let Some(other) = other_slot.read_bounded(Ordering::SeqCst, MAX_READ_RETRIES)
                else {
                    break true;
                };
                let other_state = state_of(other.word);
                if other_state == STATE_EMPTY || tag_of_word(other.word) != key_tag {
                    break false;
                }
                if other_state == STATE_CLAIMING {
                    if other_step < my_step {
                        break true;
                    }
                    if other_slot.try_update(other.seq, 0, 0).is_some() {
                        break false;
                    }
                    continue;
                }
                if self.is_expired(other.word, other.stamp, now) {
                    if other_slot.try_update(other.seq, 0, 0).is_some() {
                        if other_state == STATE_UNRECORDABLE {
                            aged_out += 1;
                        }
                        break false;
                    }
                    continue;
                }
                break true;
            };
            if conflict {
                let _ = my_slot.try_update(my_seq, 0, 0);
                return ClaimResult::Retry { aged_out };
            }
        }

        let final_word = pack_word(target_state, key_tag);
        if my_slot.try_update(my_seq, final_word, now).is_some() {
            ClaimResult::Promoted { aged_out }
        } else {
            ClaimResult::Retry { aged_out }
        }
    }

    /// Checks whether `tag` is currently unrecordable at cache use `now`, expiring any aged-out unrecordable slot for `tag`
    /// and returning `(is_unrecordable, aged_out)`.
    fn check_unrecordable(&self, tag: u64, now: u64) -> (bool, u64) {
        self.check_unrecordable_inner(tag, now, |_| {})
    }

    fn check_unrecordable_inner(
        &self,
        tag: u64,
        now: u64,
        mut on_after_word: impl FnMut(u64),
    ) -> (bool, u64) {
        debug_assert!(tag <= TAG_62_MASK, "a tag is 62 bits");
        let key_tag = fold_tag(tag);
        let table = &self.failed;
        let mask = table.len() - 1;
        let start = (tag as usize) & mask;
        let mut unrecordable = false;
        let mut aged_out = 0u64;
        for step in 0..Self::PROBES {
            let slot = &table[(start + step) & mask];
            let Some(snap) = slot.read_bounded_with_hook(
                Ordering::Acquire,
                MAX_READ_RETRIES,
                &mut on_after_word,
            ) else {
                continue;
            };
            if state_of(snap.word) != STATE_UNRECORDABLE || tag_of_word(snap.word) != key_tag {
                continue;
            }
            if self.is_expired(snap.word, snap.stamp, now) {
                if slot.try_update(snap.seq, 0, 0).is_some() {
                    aged_out += 1;
                }
            } else {
                unrecordable = true;
            }
        }
        (unrecordable, aged_out)
    }

    /// The flags the key had before this sighting (which counts), plus any unrecordable entries aged out while checking.
    fn see(&self, tag: u64, now: u64) -> (u64, u64) {
        let (is_bad, aged_out) = self.check_unrecordable(tag, now);
        let bad = if is_bad { UNRECORDABLE } else { 0 };
        let seen = if Self::find(&self.seen, tag, true) {
            SEEN
        } else {
            0
        };
        (bad | seen, aged_out)
    }

    /// Marks `tag` unrecordable at cache use `now`.
    fn mark_unrecordable(&self, tag: u64, now: u64) -> MarkOutcome {
        self.mark_unrecordable_inner(tag, now, |_| {})
    }

    fn mark_unrecordable_inner(
        &self,
        tag: u64,
        now: u64,
        mut on_before_claim: impl FnMut(usize),
    ) -> MarkOutcome {
        debug_assert!(tag <= TAG_62_MASK, "a tag is 62 bits");
        let key_tag = fold_tag(tag);
        let table = &self.failed;
        let mask = table.len() - 1;
        let start = (tag as usize) & mask;
        let mut total_aged_out = 0u64;
        let mut stuck_claim: Option<(usize, u64, usize)> = None;
        loop {
            let mut first_reusable: Option<(usize, SlotSnapshot)> = None;
            let mut own_expired: Option<(usize, SlotSnapshot)> = None;
            let mut first_transient: Option<(usize, SlotSnapshot)> = None;
            let mut start_snap: Option<SlotSnapshot> = None;
            let mut start_claim: Option<SlotSnapshot> = None;
            let mut retry = false;
            for step in 0..Self::PROBES {
                let idx = (start + step) & mask;
                let slot = &table[idx];
                let Some(snap) = slot.read_bounded(Ordering::Acquire, MAX_READ_RETRIES) else {
                    retry = true;
                    break;
                };
                let state = state_of(snap.word);
                if step == 0 {
                    if state == STATE_CLAIMING {
                        start_claim = Some(snap);
                    } else {
                        start_snap = Some(snap);
                    }
                }
                if state == STATE_EMPTY {
                    if first_reusable.is_none() {
                        first_reusable = Some((idx, snap));
                    }
                    continue;
                }
                if state == STATE_CLAIMING {
                    if tag_of_word(snap.word) == key_tag {
                        track_stuck_claim(&mut stuck_claim, slot, idx, snap.seq);
                        retry = true;
                        break;
                    }
                    continue;
                }
                if self.is_expired(snap.word, snap.stamp, now) {
                    if tag_of_word(snap.word) == key_tag && own_expired.is_none() {
                        own_expired = Some((idx, snap));
                    }
                    if first_reusable.is_none() {
                        first_reusable = Some((idx, snap));
                    }
                    continue;
                }
                if tag_of_word(snap.word) == key_tag {
                    if state == STATE_UNRECORDABLE {
                        return MarkOutcome {
                            newly_unrecordable: false,
                            aged_out: total_aged_out,
                        };
                    }
                    let next = pack_word(STATE_UNRECORDABLE, key_tag);
                    if slot.try_update(snap.seq, next, now).is_some() {
                        return MarkOutcome {
                            newly_unrecordable: true,
                            aged_out: total_aged_out,
                        };
                    }
                    retry = true;
                    break;
                }
                if state < STATE_UNRECORDABLE && first_transient.is_none() {
                    first_transient = Some((idx, snap));
                }
            }
            if retry {
                continue;
            }
            let Some((idx, expected)) = own_expired
                .or(first_reusable)
                .or(first_transient)
                .or_else(|| start_snap.map(|snap| (start, snap)))
            else {
                if let Some(claim) = start_claim {
                    track_stuck_claim(&mut stuck_claim, &table[start], start, claim.seq);
                }
                continue;
            };
            stuck_claim = None;
            let my_step = idx.wrapping_sub(start) & mask;
            on_before_claim(my_step);
            match self.try_claim_and_promote(
                start,
                my_step,
                expected,
                key_tag,
                STATE_UNRECORDABLE,
                now,
            ) {
                ClaimResult::Promoted { aged_out } => {
                    return MarkOutcome {
                        newly_unrecordable: true,
                        aged_out: total_aged_out + aged_out,
                    };
                }
                ClaimResult::Retry { aged_out } => {
                    total_aged_out += aged_out;
                }
            }
        }
    }

    /// Whether `tag` is currently marked unrecordable at cache use `now`, plus any aged-out unrecordable entries cleared.
    fn is_unrecordable(&self, tag: u64, now: u64) -> (bool, u64) {
        self.check_unrecordable(tag, now)
    }

    /// Counts a failed recording of `tag` (a recording or a re-record) at cache use `now`, returning the updated consecutive
    /// failure count (saturated at [`MAX_FAILED_RECORDINGS`]), whether this failure transitioned the key to unrecordable, and
    /// any expired unrecordable entry reclaimed while claiming a slot.
    ///
    /// Empty and expired slots in the probe window are reused. When all eight slots of the probe hold live entries for other
    /// keys, the table cannot track the key and reports [`MAX_FAILED_RECORDINGS`] without evicting those entries.
    fn failed_recording(&self, tag: u64, now: u64) -> FailedOutcome {
        self.failed_recording_inner(tag, now, |_| {})
    }

    fn failed_recording_inner(
        &self,
        tag: u64,
        now: u64,
        mut on_before_claim: impl FnMut(usize),
    ) -> FailedOutcome {
        debug_assert!(tag <= TAG_62_MASK, "a tag is 62 bits");
        let key_tag = fold_tag(tag);
        let table = &self.failed;
        let mask = table.len() - 1;
        let start = (tag as usize) & mask;
        let mut total_aged_out = 0u64;
        let mut stuck_claim: Option<(usize, u64, usize)> = None;
        loop {
            let mut first_reusable: Option<(usize, SlotSnapshot)> = None;
            let mut own_expired: Option<(usize, SlotSnapshot)> = None;
            let mut retry = false;
            for step in 0..Self::PROBES {
                let idx = (start + step) & mask;
                let slot = &table[idx];
                let Some(snap) = slot.read_bounded(Ordering::Acquire, MAX_READ_RETRIES) else {
                    retry = true;
                    break;
                };
                let state = state_of(snap.word);
                if state == STATE_EMPTY {
                    if first_reusable.is_none() {
                        first_reusable = Some((idx, snap));
                    }
                    continue;
                }
                if state == STATE_CLAIMING {
                    if tag_of_word(snap.word) == key_tag {
                        track_stuck_claim(&mut stuck_claim, slot, idx, snap.seq);
                        retry = true;
                        break;
                    }
                    continue;
                }
                if self.is_expired(snap.word, snap.stamp, now) {
                    if tag_of_word(snap.word) == key_tag && own_expired.is_none() {
                        own_expired = Some((idx, snap));
                    }
                    if first_reusable.is_none() {
                        first_reusable = Some((idx, snap));
                    }
                    continue;
                }
                if tag_of_word(snap.word) == key_tag {
                    if state >= MAX_FAILED_RECORDINGS {
                        return FailedOutcome {
                            count: MAX_FAILED_RECORDINGS,
                            newly_unrecordable: false,
                            aged_out: total_aged_out,
                        };
                    }
                    let next_count = (state + 1).min(MAX_FAILED_RECORDINGS);
                    let next = pack_word(next_count, key_tag);
                    if slot.try_update(snap.seq, next, now).is_some() {
                        return FailedOutcome {
                            count: next_count,
                            newly_unrecordable: next_count == MAX_FAILED_RECORDINGS,
                            aged_out: total_aged_out,
                        };
                    }
                    retry = true;
                    break;
                }
            }
            if retry {
                continue;
            }
            stuck_claim = None;
            let Some((idx, expected)) = own_expired.or(first_reusable) else {
                return FailedOutcome {
                    count: MAX_FAILED_RECORDINGS,
                    newly_unrecordable: false,
                    aged_out: total_aged_out,
                };
            };
            let my_step = idx.wrapping_sub(start) & mask;
            on_before_claim(my_step);
            match self.try_claim_and_promote(start, my_step, expected, key_tag, 1, now) {
                ClaimResult::Promoted { aged_out } => {
                    return FailedOutcome {
                        count: 1,
                        newly_unrecordable: 1 == MAX_FAILED_RECORDINGS,
                        aged_out: total_aged_out + aged_out,
                    };
                }
                ClaimResult::Retry { aged_out } => {
                    total_aged_out += aged_out;
                }
            }
        }
    }

    /// A recording of `tag` succeeded: clears any non-unrecordable failure entry for `tag` so its slot can be reused.
    /// Scans the full probe window so cleared slots never hide later entries in the probe.
    fn recorded(&self, tag: u64) {
        debug_assert!(tag <= TAG_62_MASK, "a tag is 62 bits");
        let key_tag = fold_tag(tag);
        let table = &self.failed;
        let mask = table.len() - 1;
        let start = (tag as usize) & mask;
        for step in 0..Self::PROBES {
            let slot = &table[(start + step) & mask];
            let Some(snap) = slot.read_bounded(Ordering::Acquire, MAX_READ_RETRIES) else {
                continue;
            };
            let state = state_of(snap.word);
            if state > STATE_EMPTY
                && state < STATE_UNRECORDABLE
                && tag_of_word(snap.word) == key_tag
            {
                let _ = slot.try_update(snap.seq, 0, 0);
            }
        }
    }
}

/// Graphs by key for any number of workers running on shared lanes, through `&self`, without a lock.
///
/// The owned [`GraphCache`] is one lane's: its graphs are replayed with `&mut`, by the lane's owner. A stage on a shared
/// [`Lane`] runs on whichever worker the lattice gives it, and a key can be running on several at once, so the graphs
/// are *instances*, pooled by key in `InstancePool`:
///
/// - **First sighting of a key**: the body runs directly (as Java's `StageGraph` runs a quantum stage by stage the first
///   time it sees its capture key). **Second sighting**: it is recorded (the recording runs the work for real). A
///   warm-up ([`warm`](Self::warm)) records at once.
/// - **A hit**: a free instance of the key is taken by one compare-and-set (the entry is claimed, not locked), updated with
///   the unit's arguments and replayed on the lane. The instance goes back to the table once the replay is enqueued. With
///   [`set_replay_as_recorded`](Self::set_replay_as_recorded) on, the update is skipped: the instance is replayed with the
///   arguments it holds.
/// - **A second concurrent user of a key** finds the instance taken and does not wait or spin: it takes another free
///   instance of the key, or records one of its own and pools it for the next. The instances of a key settle at the peak
///   number of workers that ran it at once, up to its home set's size (at most 8 per associative set, `4..=7` for smaller
///   sets at uneven capacities above 8, or `capacity` when `capacity <= 8`), and a run after warm-up allocates nothing.
/// - **A changed shape** (the body under a known key no longer matches the recording's fingerprint) runs for real and
///   records again, in place when the driver can update the executable.
/// - **Capacity counts instances**, not keys. The pool is set-associative with at most 8 slots per set (one set covering
///   the full capacity when `capacity <= 8`, giving exact global LRU; balanced sets of `4..=8` slots for larger
///   capacities so lookup, reservation, and eviction stay `O(1)`): a full set evicts its least recently used free
///   instance (Java's `MAX_CAPTURES` is least recently used too). If every instance in the key's set is in use, the unit
///   runs directly: nothing is recorded to be thrown away. Dropping an instance is safe whatever its launches are doing:
///   the driver frees an executable once they end.
/// - **A capture that fails** (the work still ran, for real) is not an error: the unit is [`Ran::Direct`], the failure is
///   counted ([`GraphStats::failed_records`]), and the key is recorded again at its next sighting. So is a failure to
///   instantiate the recorded graph (out of memory included). A re-record that fails the same way is [`Ran::Direct`] too
///   ([`GraphStats::failed_rerecords`]); the instance keeps its old recording, so the key's next run finds the shape
///   changed and tries again. Recordings and re-records of a key share one count of *consecutive* failures, cleared by a
///   success (freeing its slot for reuse). At [`MAX_FAILED_RECORDINGS`] the key is marked unrecordable
///   ([`GraphStats::unrecordable_keys`]): the instance that failed to re-record is dropped, no unit of the key pays a
///   capture while the mark is live (a free instance whose shape has changed is dropped and the unit runs directly), and a
///   unit with no free instance runs directly. A free instance of a marked key whose shape still matches keeps replaying.
///   Failed-recording and unrecordable entries age out after `failed_age_out_uses` uses of the cache
///   ([`DEFAULT_FAILED_AGE_OUT_USES`] by default, configurable through
///   [`with_capacity_and_age_out`](Self::with_capacity_and_age_out)): an aged-out unrecordable mark is counted in
///   [`GraphStats::aged_out_unrecordable`], its slot is reused, and the key receives a fresh set of recording attempts. The
///   entries live in a fixed lock-free table: when all eight slots of a key's probe hold live entries for other keys, a
///   failed recording reports [`MAX_FAILED_RECORDINGS`] without evicting those entries. A failure that is not a capture's
///   (a call refused before the body ran, a lost device) is an error, and so is an error of the body itself.
/// - **A body that does library work** (it asks for [`LaneStream::raw_stream`](crate::LaneStream::raw_stream)) cannot be
///   replayed or recorded: a pass has no stream to lend, so the library call would be skipped. A probe pass before the
///   recording, and the update pass of a hit, find the request out; the key is then marked unrecordable and its units run
///   directly with the call made (if the mark later ages out, the host-only probe detects the request again without
///   attempting a device capture).
///
/// **A replay never launches on the lane.** With several threads submitting to one stream, a `cuGraphLaunch` can overtake
/// the `cuStreamWaitEvent` its own thread issued just before it (seen with driver 615.71.09 on CUDA 13.4: a graph's work
/// ran before what it waited for, in tens of overlapping runs out of a hundred; a plain launch, one submitter per stream, or
/// a wait and a launch locked together do not do it, and neither does reusing an instance whose launch is pending). So
/// each worker forks a stream of its own from the lane for its replay (an event recorded on the lane and awaited by the
/// private stream), makes its cross-lane waits and the launch there, and joins the lane back (an event recorded on the
/// private stream and awaited by the lane); the lane's marker is recorded after that join. The private streams are
/// stocked per lane and reused: one is created only when more workers overlap than ever did. The waits are therefore an argument of the run
/// ([`run_after`](Self::run_after)), not something the stage enqueues on the lane first.
///
/// **Why the instance may go back once the replay is enqueued.** A launch's parameters are fixed when it is issued (an
/// update applies to the next launch), and the driver orders every launch of one executable behind the previous one,
/// whichever stream it is on; a stress test of overlapping quanta that returns an instance at once passes. What the replay
/// reads that the instance does not own are the recording's host buffers: the run adds a handle to them to the caller's
/// [`GraphHold`], which the caller holds in its quantum and drops in `Stage::retired`, after the device work ended, so the
/// instance, the cache and the lane may all be gone by then without the work losing them.
///
/// **Markers.** Run it inside [`Lane::submit_marked`]: the marker is claimed before the run, any `Busy` comes before any
/// recording or replay, and the marker is recorded behind it (the closure's enqueue argument is not needed: the run reaches
/// the lane through `lane`).
pub struct SharedGraphCache<G: Gpu, K> {
    pool: InstancePool<K, G::Graph>,
    sightings: Sightings,
    enabled: AtomicBool,
    replay_as_recorded: AtomicBool,
    replays: AtomicU64,
    records: AtomicU64,
    rerecords: AtomicU64,
    failed_rerecords: AtomicU64,
    failed_records: AtomicU64,
    unrecordable_keys: AtomicU64,
    aged_out_unrecordable: AtomicU64,
    directs: AtomicU64,
}

impl<G: Gpu, K> std::fmt::Debug for SharedGraphCache<G, K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SharedGraphCache")
            .field("pool", &self.pool)
            .field("failed_age_out_uses", &self.sightings.age_out_uses())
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
        Ok(Self {
            pool: InstancePool::new(instances),
            sightings: Sightings::new(instances.saturating_mul(4), failed_age_out_uses),
            enabled: AtomicBool::new(true),
            replay_as_recorded: AtomicBool::new(false),
            replays: AtomicU64::new(0),
            records: AtomicU64::new(0),
            rerecords: AtomicU64::new(0),
            failed_rerecords: AtomicU64::new(0),
            failed_records: AtomicU64::new(0),
            unrecordable_keys: AtomicU64::new(0),
            aged_out_unrecordable: AtomicU64::new(0),
            directs: AtomicU64::new(0),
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
        GraphStats {
            replays: self.replays.load(Ordering::Relaxed),
            records: self.records.load(Ordering::Relaxed),
            rerecords: self.rerecords.load(Ordering::Relaxed),
            failed_rerecords: self.failed_rerecords.load(Ordering::Relaxed),
            failed_records: self.failed_records.load(Ordering::Relaxed),
            unrecordable_keys: self.unrecordable_keys.load(Ordering::Relaxed),
            aged_out_unrecordable: self.aged_out_unrecordable.load(Ordering::Relaxed),
            directs: self.directs.load(Ordering::Relaxed),
        }
    }

    /// The instances held, in use or not, and those being recorded.
    pub fn len(&self) -> usize {
        self.pool.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pool.len() == 0
    }

    /// The most instances the cache keeps.
    pub fn capacity(&self) -> usize {
        self.pool.capacity()
    }

    /// Cache uses after which a failed-recording or unrecordable entry ages out.
    pub fn failed_age_out_uses(&self) -> u64 {
        self.sightings.age_out_uses()
    }

    /// Whether `key` has an instance (in use or not; one still being recorded does not count).
    pub fn contains(&self, key: &K) -> bool {
        self.pool.contains(tag_of(key))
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
        self.run_inner(gpu, lane, waits, key, body, hold, false)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "one body behind run, run_after and warm"
    )]
    fn run_inner<B: GraphBody<G>>(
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
        let tag = tag_of(&key);
        if let Some(mut lease) = self.pool.take(&key, tag) {
            if self.replay_as_recorded.load(Ordering::Relaxed) {
                let graph = lease.get();
                if cfg!(debug_assertions) {
                    // The check of the caller's promise: the pass the release build skips, comparing only.
                    let asked = std::cell::Cell::new(false);
                    let same = gpu.unchanged(graph, |seq| {
                        let done = seq.submit(0, |enq| body.enqueue(enq));
                        asked.set(seq.library_stream_requested());
                        done
                    });
                    // A backend that cannot compare falls back to the update pass: it catches a changed shape only.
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
                self.replays.fetch_add(1, Ordering::Relaxed);
                return Ok(Ran::Replayed);
            }
            let asked = std::cell::Cell::new(false);
            let updated = gpu.update(lease.get(), |seq| {
                let done = seq.submit(0, |enq| body.enqueue(enq));
                asked.set(seq.library_stream_requested());
                done
            });
            if asked.get() {
                // The body does library work, which a pass cannot make (it has no stream to lend) and a replay would
                // skip: it is not replayable. Nothing ran (an update touches no device): the unit runs directly, now and
                // every time.
                lease.discard();
                self.mark_unrecordable(tag);
                return self.direct(lane, waits, body, hold);
            }
            let graph = lease.get();
            return match updated {
                Ok(()) => {
                    graph.replay_on(lane, waits, hold)?;
                    self.replays.fetch_add(1, Ordering::Relaxed);
                    Ok(Ran::Replayed)
                }
                Err(GpuError::ShapeChanged { .. }) => {
                    // The body is not the recorded sequence any more: record it again (in place when the driver can).
                    wait_all(lane, waits)?;
                    let (unrecordable, aged_out) = self.sightings.is_unrecordable(tag, self.uses());
                    self.note_aged_out(aged_out);
                    if unrecordable {
                        // A marked key pays no capture: this instance is out of date and goes, and the unit runs
                        // directly. (An instance whose shape still matches keeps replaying.)
                        lease.discard();
                        return self.direct(lane, &[], body, hold);
                    }
                    let (entered, body_error) =
                        (std::cell::Cell::new(false), std::cell::Cell::new(false));
                    let again = gpu.rerecord_on(graph, &[lane], hold, |seq| {
                        entered.set(true);
                        let done = seq.submit(0, |enq| body.enqueue(enq));
                        body_error.set(done.is_err());
                        done
                    });
                    match again {
                        Ok(_) => {
                            self.sightings.recorded(tag);
                            self.rerecords.fetch_add(1, Ordering::Relaxed);
                            Ok(Ran::Rerecorded)
                        }
                        Err(GpuError::Capture(_)) if !body_error.get() => {
                            // Only the recording failed, and a failed re-record replaces nothing: the instance keeps
                            // its old recording, so the next run of the key finds the change again and tries again,
                            // until the bound of failures, when the instance goes and the key is marked.
                            self.failed_rerecords.fetch_add(1, Ordering::Relaxed);
                            let outcome = self
                                .sightings
                                .failed_recording(tag, self.uses().saturating_add(1));
                            self.note_aged_out(outcome.aged_out);
                            if outcome.newly_unrecordable {
                                self.unrecordable_keys.fetch_add(1, Ordering::Relaxed);
                            }
                            if outcome.count >= MAX_FAILED_RECORDINGS {
                                lease.discard();
                            }
                            if entered.get() {
                                // The body ran for real, unaffected by the failed capture: the unit is done.
                                self.directs.fetch_add(1, Ordering::Relaxed);
                                Ok(Ran::Direct)
                            } else {
                                // The capture failed before the body ran: the unit has not run.
                                self.direct(lane, &[], body, hold)
                            }
                        }
                        Err(other) => Err(other),
                    }
                }
                Err(other) => Err(other),
            };
        }
        // No free instance of the key: the first sighting runs directly, the second records.
        let (flags, aged_out) = self.sightings.see(tag, self.uses());
        self.note_aged_out(aged_out);
        if flags & UNRECORDABLE != 0 || (flags & SEEN == 0 && !record_now) {
            return self.direct(lane, waits, body, hold);
        }
        // A body that does library work cannot be recorded (the recording pass runs it for real, with no stream to lend, so
        // the library call would be skipped without a word): a probe pass, which touches no device, finds out first.
        let asked = std::cell::Cell::new(false);
        gpu.fingerprint(1, |seq| {
            let done = seq.submit(0, |enq| body.enqueue(enq));
            asked.set(seq.library_stream_requested());
            done
        })?;
        if asked.get() {
            self.mark_unrecordable(tag);
            return self.direct(lane, waits, body, hold);
        }
        // A slot is reserved first; with none free, the unit runs directly (nothing is recorded to be thrown away).
        let Some(slot) = self.pool.reserve(tag) else {
            return self.direct(lane, waits, body, hold);
        };
        wait_all(lane, waits)?;
        let (entered, body_error) = (std::cell::Cell::new(false), std::cell::Cell::new(false));
        let recorded = gpu.record_on(&[lane], hold, |seq| {
            entered.set(true);
            let done = seq.submit(0, |enq| body.enqueue(enq));
            body_error.set(done.is_err());
            done
        });
        match recorded {
            Ok(graph) => {
                self.sightings.recorded(tag);
                self.records.fetch_add(1, Ordering::Relaxed);
                slot.fill(key, graph);
                Ok(Ran::Recorded)
            }
            Err(GpuError::Capture(_)) if !body_error.get() => {
                // Only the recording failed. The key is recorded again at its next sighting; after the bound of failed
                // recordings its units run directly until the mark ages out.
                self.failed_records.fetch_add(1, Ordering::Relaxed);
                let outcome = self
                    .sightings
                    .failed_recording(tag, self.uses().saturating_add(1));
                self.note_aged_out(outcome.aged_out);
                if outcome.newly_unrecordable {
                    self.unrecordable_keys.fetch_add(1, Ordering::Relaxed);
                }
                drop(slot);
                if entered.get() {
                    // The body ran for real, unaffected by the failed capture: the unit is done.
                    self.directs.fetch_add(1, Ordering::Relaxed);
                    Ok(Ran::Direct)
                } else {
                    // The capture failed before the body ran (the shadow could not be started): the unit has not run.
                    self.direct(lane, &[], body, hold)
                }
            }
            Err(other) => Err(other),
        }
    }

    /// Total completed uses of this cache, derived from its existing counters with no extra atomic update on replay hits.
    fn uses(&self) -> u64 {
        self.replays
            .load(Ordering::Relaxed)
            .saturating_add(self.records.load(Ordering::Relaxed))
            .saturating_add(self.rerecords.load(Ordering::Relaxed))
            .saturating_add(self.directs.load(Ordering::Relaxed))
    }

    fn note_aged_out(&self, count: u64) {
        if count > 0 {
            self.aged_out_unrecordable
                .fetch_add(count, Ordering::Relaxed);
        }
    }

    /// Marks the key unrecordable, and counts it once.
    fn mark_unrecordable(&self, tag: u64) {
        let outcome = self
            .sightings
            .mark_unrecordable(tag, self.uses().saturating_add(1));
        self.note_aged_out(outcome.aged_out);
        if outcome.newly_unrecordable {
            self.unrecordable_keys.fetch_add(1, Ordering::Relaxed);
        }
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
        self.directs.fetch_add(1, Ordering::Relaxed);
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
        self.run_inner(gpu, lane, &[], key, body, hold, true)
    }

    /// Drops the free instances whose key `keep` refuses (an old shape, a released prepare); instances in use stay for
    /// the next call. Returns how many went.
    pub fn retain(&self, keep: impl Fn(&K) -> bool) -> usize {
        self.pool.retain(keep)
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

/// The shared cache over the fake device: instances by key, taken by claim, the hold of what the work reads.
#[cfg(all(test, feature = "fake"))]
#[path = "../tests/unit/graph_cache/shared_tests.rs"]
mod shared_tests;
