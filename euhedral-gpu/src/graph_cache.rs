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
mod tests {
    use std::sync::Arc;

    use crate::fake::{FakeGpu, FakeKernel, FakeStream};
    use crate::{Args, Dim3, Launch, Module, StreamOptions};

    use super::*;

    /// A sequence of `launches` launches of one kernel, each with its own argument, over the fake device.
    struct Steps<'a> {
        kernel: &'a FakeKernel,
        launches: u32,
        value: u32,
    }

    impl GraphBody<FakeGpu> for Steps<'_> {
        fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            for i in 0..self.launches {
                let launch = Launch {
                    grid: Dim3::x(1),
                    block: Dim3::x(32),
                    shared_bytes: 0,
                    programmatic: false,
                };
                // SAFETY: the fake device reads no addresses.
                unsafe { enq.launch(self.kernel, launch, &Args::new().arg(self.value + i))? };
            }
            Ok(())
        }
    }

    fn rig() -> (Arc<FakeGpu>, FakeStream, FakeKernel) {
        let gpu = FakeGpu::new();
        gpu.define("steps", |_, _, _| Ok(()));
        let (_pool, mut streams) = gpu
            .open_lanes(&["lane"], StreamOptions::default())
            .expect("a lane");
        let module = crate::fake::FakeModule::from_source(&gpu, "steps", &Default::default())
            .expect("a module");
        let kernel = module.kernel("steps").expect("a kernel");
        (gpu, streams.remove(0), kernel)
    }

    const KEY: (u16, u32, u64) = (1, 0, 7);

    #[test]
    fn a_new_key_records_and_the_next_unit_updates_and_replays() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::new();
        let mut body = Steps {
            kernel: &kernel,
            launches: 4,
            value: 10,
        };
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Recorded
        );
        body.value = 20;
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Replayed
        );
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Replayed
        );
        assert_eq!(
            cache.stats(),
            GraphStats {
                replays: 2,
                records: 1,
                rerecords: 0,
                directs: 0,
                ..Default::default()
            }
        );
        assert_eq!(cache.len(), 1);
    }

    #[test]
    fn variants_and_shapes_are_separate_graphs() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::new();
        let mut body = Steps {
            kernel: &kernel,
            launches: 3,
            value: 0,
        };
        for key in [KEY, (1, 1, 7), (1, 0, 8)] {
            assert_eq!(
                cache.run(&gpu, &mut stream, key, &mut body).unwrap(),
                Ran::Recorded
            );
        }
        assert_eq!(cache.len(), 3);
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Replayed
        );
    }

    #[test]
    fn a_body_of_another_shape_under_a_known_key_is_recorded_again() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::new();
        let mut body = Steps {
            kernel: &kernel,
            launches: 3,
            value: 0,
        };
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap();
        body.launches = 5;
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Rerecorded
        );
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Replayed
        );
        assert_eq!(cache.len(), 1, "one graph per key");
    }

    #[test]
    fn a_warm_up_records_once_and_replays_nothing() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::new();
        let mut body = Steps {
            kernel: &kernel,
            launches: 2,
            value: 0,
        };
        assert_eq!(
            cache.warm(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            cache.warm(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Present
        );
        assert_eq!(
            cache.stats(),
            GraphStats {
                replays: 0,
                records: 1,
                rerecords: 0,
                directs: 0,
                ..Default::default()
            }
        );
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Replayed,
            "the first unit pays no recording"
        );
    }

    #[test]
    fn a_stale_key_is_freed_by_the_retirement_not_at_once() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::new();
        let mut body = Steps {
            kernel: &kernel,
            launches: 2,
            value: 0,
        };
        for shape in 0..3u64 {
            cache
                .run(&gpu, &mut stream, (1, 0, shape), &mut body)
                .unwrap();
        }
        cache.retain(|k| k.2 == 2);
        assert_eq!((cache.len(), cache.stale()), (1, 2));
        assert_eq!(cache.free_stale(), 2);
        assert_eq!(cache.stale(), 0);
        assert!(cache.contains(&(1, 0, 2)));
    }

    #[test]
    fn with_caching_off_the_body_runs_as_direct_launches() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::new();
        cache.set_enabled(false);
        let mut body = Steps {
            kernel: &kernel,
            launches: 2,
            value: 0,
        };
        assert_eq!(
            cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
            Ran::Direct
        );
        assert!(cache.is_empty());
    }

    #[test]
    fn the_cache_is_bounded() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, _>::with_capacity(4);
        let mut body = Steps {
            kernel: &kernel,
            launches: 1,
            value: 0,
        };
        for shape in 0..9u64 {
            cache
                .run(&gpu, &mut stream, (1, 0, shape), &mut body)
                .unwrap();
        }
        assert_eq!(cache.len(), 4);
        assert_eq!(cache.stale(), 5);
    }

    #[test]
    fn many_entries_lookup_fifo_eviction_and_retain_preserve_order_without_leaks() {
        const CAP: usize = 64;
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, u64>::with_capacity(CAP);
        let initial_slab_cap = cache.entries.capacity();
        let mut body = Steps {
            kernel: &kernel,
            launches: 1,
            value: 0,
        };

        // Fill to capacity.
        for k in 0..CAP as u64 {
            assert_eq!(
                cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
                Ran::Recorded
            );
        }
        assert_eq!(cache.len(), CAP);
        assert_eq!(cache.stale(), 0);

        // Warm hits replay without evicting or changing FIFO order.
        for k in (0..CAP as u64).rev() {
            assert!(cache.contains(&k));
            assert_eq!(
                cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
                Ran::Replayed
            );
        }

        // Insert another CAP keys: keys 0..CAP are evicted in FIFO order.
        for k in (CAP as u64)..(2 * CAP as u64) {
            assert_eq!(
                cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
                Ran::Recorded
            );
        }
        assert_eq!(cache.len(), CAP);
        assert_eq!(cache.stale(), CAP);
        assert_eq!(cache.free_stale(), CAP);
        for k in 0..CAP as u64 {
            assert!(!cache.contains(&k), "oldest key {k} should be evicted");
        }
        for k in (CAP as u64)..(2 * CAP as u64) {
            assert!(cache.contains(&k), "recent key {k} should remain");
        }

        // Retain a sparse subset (removes head, interior, and tail entries in one pass).
        cache.retain(|&k| k % 4 == 1);
        let kept: Vec<u64> = ((CAP as u64)..(2 * CAP as u64))
            .filter(|k| k % 4 == 1)
            .collect();
        assert_eq!(cache.len(), kept.len());
        assert_eq!(cache.stale(), CAP - kept.len());
        assert_eq!(cache.free_stale(), CAP - kept.len());
        for &k in &kept {
            assert!(cache.contains(&k));
            assert_eq!(
                cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
                Ran::Replayed
            );
        }

        // Fill back to CAP and insert 3 more keys: the 3 oldest surviving `kept` keys must evict first.
        let fill_start = 1_000u64;
        let to_fill = CAP - kept.len();
        for offset in 0..(to_fill + 3) as u64 {
            assert_eq!(
                cache
                    .run(&gpu, &mut stream, fill_start + offset, &mut body)
                    .unwrap(),
                Ran::Recorded
            );
        }
        assert_eq!(cache.len(), CAP);
        assert_eq!(cache.stale(), 3);
        assert_eq!(cache.free_stale(), 3);
        for &k in &kept[..3] {
            assert!(!cache.contains(&k), "oldest retained key {k} should evict");
        }
        for &k in &kept[3..] {
            assert!(cache.contains(&k), "newer retained key {k} should stay");
        }
        assert_eq!(
            cache.entries.capacity(),
            initial_slab_cap,
            "slab reuses freed slots without reallocating"
        );
        assert_eq!(cache.index.len(), cache.len());
        assert_eq!(cache.order.len(), cache.len());
    }

    #[test]
    fn failed_record_on_full_cache_preserves_existing_entries() {
        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, u64>::with_capacity(2);
        let mut body = Steps {
            kernel: &kernel,
            launches: 1,
            value: 0,
        };
        cache.run(&gpu, &mut stream, 1, &mut body).unwrap();
        cache.run(&gpu, &mut stream, 2, &mut body).unwrap();
        gpu.fail_next_recording();
        assert!(cache.run(&gpu, &mut stream, 3, &mut body).is_err());
        assert_eq!(cache.len(), 2);
        assert_eq!(cache.stale(), 0);
        assert!(cache.contains(&1) && cache.contains(&2) && !cache.contains(&3));
    }

    #[test]
    fn retain_panic_leaves_cache_consistent() {
        use std::panic::{AssertUnwindSafe, catch_unwind};

        let (gpu, mut stream, kernel) = rig();
        let mut cache = GraphCache::<FakeGpu, u64>::with_capacity(8);
        let mut body = Steps {
            kernel: &kernel,
            launches: 1,
            value: 0,
        };
        for k in 0..6u64 {
            cache.run(&gpu, &mut stream, k, &mut body).unwrap();
        }
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            cache.retain(|&k| {
                assert!(k != 3, "stop mid-pass");
                k % 2 == 0
            });
        }));
        assert!(panicked.is_err());
        assert_eq!(cache.index.len(), cache.len());
        assert_eq!(cache.order.len(), cache.len());
        // Keys 0, 2 were kept; key 1 was removed to stale; keys 3, 4, 5 were untouched before the panic.
        assert!(!cache.contains(&1));
        for k in [0, 2, 3, 4, 5] {
            assert!(cache.contains(&k));
            assert_eq!(
                cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
                Ran::Replayed
            );
        }
        assert_eq!(cache.free_stale(), 1);
    }
}

/// The shared cache over the fake device: instances by key, taken by claim, the hold of what the work reads.
#[cfg(all(test, feature = "fake"))]
mod shared_tests {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Barrier, Condvar, Mutex};
    use std::thread;
    #[cfg(not(miri))]
    use std::time::{Duration, Instant};

    use crate::fake::{FakeGpu, FakeKernel, FakeModule, FakeQueue};
    use crate::{Args, Dim3, Lane, Launch, Module, StreamOptions};

    use super::*;

    const KEY: (u16, u32, u64) = (1, 0, 7);

    /// A kernel that adds its second argument to the word its first names.
    fn rig() -> (Arc<FakeGpu>, Arc<FakeQueue>, FakeKernel, u64) {
        let gpu = FakeGpu::new();
        gpu.define("addv", |mem, _launch, args| {
            let at = args.read::<u64>(0).unwrap();
            let by = args.read::<u32>(1).unwrap();
            let word = mem.bytes_mut(at, 4)?;
            let v = u32::from_le_bytes(word.try_into().unwrap()) + by;
            word.copy_from_slice(&v.to_le_bytes());
            Ok(())
        });
        let lanes = crate::open_shared_lanes(
            &gpu,
            &[(
                "lane",
                StreamOptions {
                    markers: 1024,
                    ..StreamOptions::default()
                },
            )],
        )
        .expect("a lane");
        let lane = lanes.pool.lane(euhedral_graph::LaneId(0)).unwrap().clone();
        let module = FakeModule::from_source(&gpu, "addv", &Default::default()).unwrap();
        let kernel = module.kernel("addv").unwrap();
        let word = gpu.alloc(4);
        (gpu, lane, kernel, word)
    }

    fn word(gpu: &FakeGpu, at: u64) -> u32 {
        u32::from_le_bytes(gpu.read(at, 4).try_into().unwrap())
    }

    /// `launches` launches that add `by` to the word, and a value kept for them.
    struct Adds<'a> {
        kernel: &'a FakeKernel,
        word: u64,
        launches: u32,
        by: u32,
        keeps: Option<Arc<AtomicUsize>>,
        /// Called inside every pass, to hold threads together.
        inside: Option<&'a Barrier>,
    }

    struct Counted(Arc<AtomicUsize>);

    impl Drop for Counted {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    impl GraphBody<FakeGpu> for Adds<'_> {
        fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            if let Some(barrier) = self.inside {
                barrier.wait();
            }
            for _ in 0..self.launches {
                let launch = Launch {
                    grid: Dim3::x(1),
                    block: Dim3::x(32),
                    shared_bytes: 0,
                    programmatic: false,
                };
                // SAFETY: a live fake allocation.
                unsafe {
                    enq.launch(
                        self.kernel,
                        launch,
                        &Args::new().device(self.word).arg(self.by),
                    )?
                };
            }
            if let Some(count) = &self.keeps {
                enq.keep(Box::new(Counted(count.clone())));
            }
            Ok(())
        }
    }

    fn body<'a>(kernel: &'a FakeKernel, word: u64, launches: u32, by: u32) -> Adds<'a> {
        Adds {
            kernel,
            word,
            launches,
            by,
            keeps: None,
            inside: None,
        }
    }

    #[test]
    fn the_first_sighting_runs_directly_the_second_records_and_the_next_replays_on_the_lane() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 10);
        let mut ran = |cache: &SharedGraphCache<FakeGpu, _>, b: &mut Adds<'_>| {
            cache.run(&gpu, &lane, KEY, b, &mut hold).unwrap()
        };
        assert_eq!(ran(&cache, &mut b), Ran::Direct, "first sighting");
        assert!(cache.is_empty());
        assert_eq!(ran(&cache, &mut b), Ran::Recorded, "second sighting");
        b.by = 1;
        assert_eq!(ran(&cache, &mut b), Ran::Replayed);
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 20 + 20 + 2, "every run did its work, once");
        assert_eq!(
            cache.stats(),
            GraphStats {
                replays: 1,
                records: 1,
                rerecords: 0,
                directs: 1,
                ..Default::default()
            }
        );
        assert_eq!(cache.len(), 1);
    }

    /// A body that counts its calls.
    struct Calls<'a> {
        inner: Adds<'a>,
        calls: usize,
    }

    impl GraphBody<FakeGpu> for Calls<'_> {
        fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            self.calls += 1;
            self.inner.enqueue(enq)
        }
    }

    /// A hit replayed as recorded launches the graph: in a release build the body is not called at all; with debug
    /// assertions it is called once, to check the promise.
    #[test]
    fn a_hit_replayed_as_recorded_runs_no_pass_of_the_body() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        cache.set_replay_as_recorded(true);
        let mut hold = GraphHold::new();
        let mut b = Calls {
            inner: body(&kernel, at, 2, 10),
            calls: 0,
        };
        assert_eq!(
            cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        ); // +20
        let after_record = b.calls;
        for _ in 0..3 {
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Replayed
            ); // +20
        }
        let passes = b.calls - after_record;
        if cfg!(debug_assertions) {
            assert_eq!(passes, 3, "debug builds check each hit with one pass");
        } else {
            assert_eq!(passes, 0, "release builds run no pass");
        }
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 80, "the recording ran four times");
        assert_eq!(cache.stats().replays, 3);
    }

    /// With the option off a hit runs the update pass, which applies the new arguments.
    #[test]
    fn with_the_option_off_a_hit_runs_the_pass_and_applies_new_arguments() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = Calls {
            inner: body(&kernel, at, 1, 10),
            calls: 0,
        };
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // +10
        let after_record = b.calls;
        b.inner.by = 1;
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        ); // +1
        assert_eq!(b.calls - after_record, 1);
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 11);
    }

    /// A key that hides a changed argument is caught on the hit in a build with debug assertions.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "the key does not cover every argument")]
    fn a_hit_replayed_as_recorded_panics_when_the_key_hides_a_changed_argument() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        cache.set_replay_as_recorded(true);
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 10);
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
        b.by = 11;
        let _ = cache.run(&gpu, &lane, KEY, &mut b, &mut hold);
    }

    /// A body that asks for a library stream once `library` is set.
    struct Library<'a> {
        inner: Adds<'a>,
        library: bool,
    }

    impl GraphBody<FakeGpu> for Library<'_> {
        fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            if self.library {
                let _ = enq.raw_stream();
            }
            self.inner.enqueue(enq)
        }
    }

    /// A hit whose body now does library work is caught in a build with debug assertions.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "asks for a library stream")]
    fn a_hit_replayed_as_recorded_panics_when_the_body_now_asks_for_a_library_stream() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        cache.set_replay_as_recorded(true);
        let mut hold = GraphHold::new();
        let mut b = Library {
            inner: body(&kernel, at, 2, 10),
            library: false,
        };
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
        b.library = true;
        let _ = cache.run(&gpu, &lane, KEY, &mut b, &mut hold);
    }

    /// The same for a changed shape.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "the key does not cover the shape")]
    fn a_hit_replayed_as_recorded_panics_when_the_key_hides_a_changed_shape() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        cache.set_replay_as_recorded(true);
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 10);
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
        b.launches = 3;
        let _ = cache.run(&gpu, &lane, KEY, &mut b, &mut hold);
    }

    /// A re-record whose capture fails after the body ran is a unit that ran: not an error, counted, and the instance
    /// stays as it was, so the next run of the key records again.
    #[test]
    fn a_rerecord_that_fails_after_the_body_ran_is_a_direct_unit_and_the_next_run_records_again() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);
        assert_eq!(
            cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        ); // +2
        b.launches = 3;
        gpu.fail_next_recording();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        ); // +3, once
        assert_eq!(cache.stats().failed_rerecords, 1);
        assert_eq!(cache.stats().rerecords, 0);
        assert_eq!(cache.len(), 1, "the instance stays in the pool");
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Rerecorded
        ); // +3
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        ); // +3
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 2 + 3 + 3 + 3, "every unit ran exactly once");
        let stats = cache.stats();
        assert_eq!((stats.rerecords, stats.failed_rerecords), (1, 1));
        assert_eq!((stats.replays, stats.directs), (1, 1));
    }

    /// A re-record that fails before the body ran leaves the unit to run directly, once.
    #[test]
    fn a_rerecord_that_fails_before_the_body_ran_runs_the_unit_directly() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // +2
        b.launches = 3;
        gpu.fail_next_recording_before_the_body();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        ); // +3
        assert_eq!(cache.stats().failed_rerecords, 1);
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Rerecorded
        ); // +3
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 2 + 3 + 3);
    }

    #[test]
    fn variants_shapes_warm_ups_and_retain_work_as_the_owned_caches() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 3, 0);
        for key in [KEY, (1, 1, 7), (1, 0, 8)] {
            assert_eq!(
                cache.warm(&gpu, &lane, key, &mut b, &mut hold).unwrap(),
                Ran::Recorded,
                "a warm-up records at once"
            );
        }
        assert_eq!(cache.len(), 3);
        b.launches = 5;
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Rerecorded
        );
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        );
        assert_eq!(cache.len(), 3, "one instance per key");
        assert_eq!(
            cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Present
        );
        assert_eq!(
            cache
                .warm(&gpu, &lane, (9, 9, 9), &mut b, &mut hold)
                .unwrap(),
            Ran::Recorded
        );
        assert_eq!(cache.retain(|k| k.0 == 1), 1);
        assert!(!cache.contains(&(9, 9, 9)) && cache.contains(&KEY));
    }

    /// Capacity counts instances, and a full cache evicts the least recently used free one.
    #[test]
    fn the_capacity_counts_instances_and_a_full_cache_evicts_the_least_recently_used() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::with_capacity(3);
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 0);
        for shape in 0..3u64 {
            cache
                .warm(&gpu, &lane, (1, 0, shape), &mut b, &mut hold)
                .unwrap();
        }
        // Key 0 is used again: key 1 is the oldest.
        assert_eq!(
            cache
                .run(&gpu, &lane, (1, 0, 0), &mut b, &mut hold)
                .unwrap(),
            Ran::Replayed
        );
        cache
            .warm(&gpu, &lane, (1, 0, 3), &mut b, &mut hold)
            .unwrap();
        assert_eq!(cache.len(), 3);
        assert_eq!(cache.capacity(), 3);
        assert!(
            cache.contains(&(1, 0, 0)) && cache.contains(&(1, 0, 2)) && cache.contains(&(1, 0, 3))
        );
        assert!(!cache.contains(&(1, 0, 1)), "the least recently used went");
    }

    /// One failed recording is transient: the key is recorded at its next sighting and replays after.
    #[test]
    fn a_capture_that_fails_once_runs_the_work_and_the_key_records_at_a_later_sighting() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        let mut run = || cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
        assert_eq!(run(), Ran::Direct, "first sighting");
        gpu.fail_next_recording();
        assert_eq!(
            run(),
            Ran::Direct,
            "the capture failed: the unit ran directly"
        );
        assert!(cache.is_empty(), "a failed recording leaves no slot behind");
        assert_eq!(run(), Ran::Recorded, "tried again");
        assert_eq!(run(), Ran::Replayed);
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 4, "every unit's work ran once");
        let stats = cache.stats();
        assert_eq!((stats.failed_records, stats.unrecordable_keys), (1, 0));
        assert_eq!((stats.records, stats.replays, stats.directs), (1, 1, 2));
    }

    /// A key whose recordings fail the bound's number of times is not recorded again, and the cache says so.
    #[test]
    fn a_key_whose_recordings_keep_failing_becomes_unrecordable() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // first sighting
        for failed in 1..=MAX_FAILED_RECORDINGS {
            gpu.fail_next_recording();
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
            let stats = cache.stats();
            assert_eq!(stats.failed_records, failed);
            assert_eq!(
                stats.unrecordable_keys,
                u64::from(failed == MAX_FAILED_RECORDINGS)
            );
        }
        for _ in 0..3 {
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct,
                "never recorded again"
            );
        }
        assert_eq!(cache.stats().records, 0);
        assert!(cache.is_empty());
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 1 + 3 + 3, "every unit's work ran once");
        // A key that never failed still records.
        assert_eq!(
            cache
                .warm(&gpu, &lane, (2, 2, 2), &mut b, &mut hold)
                .unwrap(),
            Ran::Recorded
        );
    }

    /// A capture that cannot start fails before the body ran: the unit has not run, so it runs directly, once.
    #[test]
    fn a_capture_that_fails_before_the_body_ran_still_runs_the_unit_once() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // first sighting
        gpu.fail_next_recording_before_the_body();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 2, "two units, each run exactly once");
        assert_eq!(cache.stats().directs, 2);
        assert!(cache.is_empty());
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Recorded,
            "the key is tried again"
        );
    }

    /// A failed re-record counts in the key's count; at the bound the instance goes, the key is marked, and no unit pays a
    /// capture again.
    #[test]
    fn rerecords_that_keep_failing_mark_the_key_and_drop_its_instance() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // +2
        b.launches = 3;
        for failed in 1..=MAX_FAILED_RECORDINGS {
            gpu.fail_next_recording();
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
            assert_eq!(cache.stats().failed_rerecords, failed);
        }
        assert_eq!(cache.stats().unrecordable_keys, 1);
        assert!(!cache.contains(&KEY), "the stale instance went");
        // No capture is paid any more: the hook would fire on one.
        gpu.fail_next_recording();
        for _ in 0..3 {
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
        }
        assert_eq!(cache.stats().failed_rerecords, MAX_FAILED_RECORDINGS);
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 2 + 3 * 6);
    }

    /// A marked key's free instance of another shape is dropped and the unit runs directly; one that still matches replays.
    #[test]
    fn a_marked_keys_instance_replays_while_its_shape_matches_and_goes_when_it_changes() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
        assert!(
            cache
                .sightings
                .mark_unrecordable(tag_of(&KEY), cache.uses())
                .newly_unrecordable
        );
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        );
        b.launches = 3;
        gpu.fail_next_recording();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        assert!(!cache.contains(&KEY));
        assert_eq!(cache.stats().failed_rerecords, 0, "no capture was tried");
    }

    /// Eight other keys' words in a key's probe make its count the bound at once.
    #[test]
    fn a_full_probe_counts_a_key_at_the_bound() {
        let sightings = Sightings::new(8, DEFAULT_FAILED_AGE_OUT_USES); // one probe covers the table
        for k in 0..8u64 {
            assert_eq!(sightings.failed_recording(k * 1000 + 1, 1).count, 1);
        }
        assert_eq!(
            sightings.failed_recording(424_242, 1).count,
            MAX_FAILED_RECORDINGS
        );
        assert_eq!(
            sightings.failed_recording(1, 1).count,
            2,
            "a counted key is still counted"
        );
    }

    /// A success clears the count of consecutive failures; a key with no word gets none.
    #[test]
    fn a_recording_that_succeeds_clears_the_keys_count() {
        let sightings = Sightings::new(64, DEFAULT_FAILED_AGE_OUT_USES);
        let key = tag_of(&KEY);
        sightings.recorded(key); // no word: nothing to clear
        assert_eq!(sightings.failed_recording(key, 1).count, 1);
        assert_eq!(sightings.failed_recording(key, 2).count, 2);
        sightings.recorded(key);
        assert_eq!(sightings.failed_recording(key, 3).count, 1);
        assert_eq!(sightings.failed_recording(key, 4).count, 2);
    }

    /// Failures separated by successes never mark the key.
    #[test]
    fn failures_apart_do_not_add_up() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);
        for _ in 0..(MAX_FAILED_RECORDINGS + 1) {
            cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
            b.launches = 3;
            gpu.fail_next_recording();
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // fails
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Rerecorded,
                "the success clears"
            );
            cache.retain(|_| false);
            b.launches = 2;
        }
        let stats = cache.stats();
        assert_eq!(stats.failed_rerecords, MAX_FAILED_RECORDINGS + 1);
        assert_eq!(stats.unrecordable_keys, 0);
    }

    /// Threads counting one key at the same instant lose no update, and each count up to the bound is handed out once.
    #[test]
    fn threads_failing_one_key_together_lose_no_update() {
        use std::sync::Barrier;
        const THREADS: usize = 3;
        let rounds = if cfg!(miri) { 5 } else { 20_000 };
        // Fresh tables and keys per round, so a round starts from no word; the barrier releases the threads together.
        let tables: Vec<Sightings> = (0..rounds)
            .map(|_| Sightings::new(16, DEFAULT_FAILED_AGE_OUT_USES))
            .collect();
        let start = Barrier::new(THREADS);
        let results: Vec<Vec<u64>> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..THREADS)
                .map(|_| {
                    scope.spawn(|| {
                        tables
                            .iter()
                            .map(|table| {
                                start.wait();
                                table.failed_recording(tag_of(&KEY), 1).count
                            })
                            .collect::<Vec<u64>>()
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for round in 0..rounds {
            let mut counts: Vec<u64> = results.iter().map(|r| r[round]).collect();
            counts.sort_unstable();
            assert_eq!(
                counts,
                [1, 2, 3],
                "round {round}: each count handed out once"
            );
        }
    }

    /// A body's own error is the unit's error, not a failed capture that the cache absorbs.
    #[test]
    fn a_bodys_own_capture_error_is_returned_not_absorbed() {
        /// Runs `inner`, but its second call (after the update or probe pass: the recording) fails.
        struct FailsOnSecondCall<'a> {
            inner: Adds<'a>,
            calls: u32,
        }
        impl GraphBody<FakeGpu> for FailsOnSecondCall<'_> {
            fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
                &mut self,
                enq: &mut E,
            ) -> Result<(), GpuError> {
                self.calls += 1;
                self.inner.enqueue(enq)?;
                if self.calls == 2 {
                    return Err(GpuError::Capture("the body's own".into()));
                }
                Ok(())
            }
        }
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut good = body(&kernel, at, 2, 1);
        cache.warm(&gpu, &lane, KEY, &mut good, &mut hold).unwrap();
        // The re-record path: another shape, so the update pass is call 1 and the recording is call 2.
        let mut bad = FailsOnSecondCall {
            inner: body(&kernel, at, 3, 1),
            calls: 0,
        };
        let again = cache.run(&gpu, &lane, KEY, &mut bad, &mut hold);
        assert!(
            matches!(&again, Err(GpuError::Capture(m)) if m == "the body's own"),
            "{again:?}"
        );
        assert_eq!(cache.stats().failed_rerecords, 0);
        // The first-recording path: the probe pass is call 1 and the recording is call 2.
        let mut bad = FailsOnSecondCall {
            inner: body(&kernel, at, 2, 1),
            calls: 0,
        };
        let first = cache.warm(&gpu, &lane, (7, 7, 7), &mut bad, &mut hold);
        assert!(
            matches!(&first, Err(GpuError::Capture(m)) if m == "the body's own"),
            "{first:?}"
        );
        assert_eq!(cache.stats().failed_records, 0);
    }

    /// The counts of failed recordings are per key, and survive other keys' failures.
    #[test]
    fn failed_recordings_are_counted_per_key() {
        let sightings = Sightings::new(64, DEFAULT_FAILED_AGE_OUT_USES);
        let (a, b) = (tag_of(&(1u16, 1u32, 1u64)), tag_of(&(2u16, 2u32, 2u64)));
        assert_eq!(sightings.failed_recording(a, 1).count, 1);
        assert_eq!(sightings.failed_recording(b, 1).count, 1);
        assert_eq!(sightings.failed_recording(a, 1).count, 2);
        let third = sightings.failed_recording(a, 1);
        assert_eq!(third.count, 3);
        assert!(third.newly_unrecordable, "reaching the bound marks once");
        let sat = sightings.failed_recording(a, 1);
        assert_eq!(sat.count, 3, "saturates");
        assert!(!sat.newly_unrecordable, "already marked");
        assert_eq!(sightings.failed_recording(b, 1).count, 2);
        assert!(!sightings.mark_unrecordable(a, 1).newly_unrecordable);
        assert!(sightings.mark_unrecordable(b, 1).newly_unrecordable);
        assert!(
            !sightings.mark_unrecordable(b, 1).newly_unrecordable,
            "marked once"
        );
    }

    /// An unrecordable mark is not forgotten by a crowd of other keys' sightings.
    #[test]
    fn a_crowd_of_sightings_does_not_forget_an_unrecordable_key() {
        let sightings = Sightings::new(16, DEFAULT_FAILED_AGE_OUT_USES);
        let bad = tag_of(&(9u16, 9u32, 9u64));
        sightings.mark_unrecordable(bad, 1);
        for key in 0..(if cfg!(miri) { 200 } else { 50_000u64 }) {
            sightings.see(tag_of(&(1u16, 1u32, key)), 1);
        }
        assert_eq!(sightings.see(bad, 1).0 & UNRECORDABLE, UNRECORDABLE);
    }

    #[test]
    fn caching_off_runs_the_body_directly_and_holds_what_it_keeps() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        cache.set_enabled(false);
        let drops = Arc::new(AtomicUsize::new(0));
        let mut b = body(&kernel, at, 1, 3);
        b.keeps = Some(drops.clone());
        let mut hold = GraphHold::new();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), 3);
        assert_eq!(drops.load(Ordering::SeqCst), 0, "the hold keeps it");
        drop(hold);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert!(cache.is_empty());
    }

    /// What the recording keeps lives until the caller's hold is dropped: not until the cache, the graph or the lane are
    /// gone, and not before the hold of the last run that used it.
    #[test]
    fn what_a_recording_keeps_is_held_by_the_callers_until_they_drop_their_holds() {
        let (gpu, lane, kernel, at) = rig();
        let drops = Arc::new(AtomicUsize::new(0));
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut recorded = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        b.keeps = Some(drops.clone());
        cache.warm(&gpu, &lane, KEY, &mut b, &mut recorded).unwrap();
        let mut replayed = GraphHold::new();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut replayed).unwrap(),
            Ran::Replayed
        );
        // The probe pass before the recording and the update pass before the replay each dropped the value they made.
        assert_eq!(
            drops.load(Ordering::SeqCst),
            2,
            "the probe's and the update pass's values"
        );
        // The cache goes (the instance with it): the work in flight still has its buffers.
        drop(cache);
        gpu.run_until_idle();
        assert_eq!(drops.load(Ordering::SeqCst), 2);
        drop(recorded);
        assert_eq!(
            drops.load(Ordering::SeqCst),
            2,
            "the replay's hold has it too"
        );
        drop(replayed);
        assert_eq!(
            drops.load(Ordering::SeqCst),
            3,
            "released with the last hold"
        );
    }

    /// A replayed instance goes back once its replay is enqueued: the next unit of the key takes it at once, and no instance
    /// is added.
    #[test]
    fn a_replayed_instance_goes_back_once_the_replay_is_enqueued() {
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut b = body(&kernel, at, 1, 1);
        let mut holds: Vec<GraphHold> = (0..4).map(|_| GraphHold::new()).collect();
        cache.warm(&gpu, &lane, KEY, &mut b, &mut holds[0]).unwrap();
        for hold in &mut holds[1..] {
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, hold).unwrap(),
                Ran::Replayed
            );
        }
        assert_eq!(
            cache.len(),
            1,
            "the holds are alive, and no instance was added"
        );
    }

    /// Workers that run one key at once each get an instance of their own: none waits for another (they are held together
    /// inside the passes, so a wait would never end), and every replay runs.
    #[test]
    fn workers_running_one_key_at_once_each_get_their_own_instance_and_no_one_waits() {
        const N: usize = 4;
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::with_capacity(16);
        let barrier = Barrier::new(N);
        let round = |expect: Ran, warm: bool| {
            let ran = std::thread::scope(|scope| {
                let threads: Vec<_> = (0..N)
                    .map(|_| {
                        scope.spawn(|| {
                            let mut hold = GraphHold::new();
                            let mut b = body(&kernel, at, 1, 1);
                            b.inside = Some(&barrier);
                            if warm {
                                cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap()
                            } else {
                                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap()
                            }
                        })
                    })
                    .collect();
                threads
                    .into_iter()
                    .map(|t| t.join().unwrap())
                    .collect::<Vec<_>>()
            });
            assert!(ran.iter().all(|r| *r == expect), "{ran:?}");
        };
        // None has an instance: all record at once (a warm-up records without waiting for a second sighting).
        round(Ran::Recorded, true);
        assert_eq!(cache.len(), N);
        // Each takes one of the N instances at the same moment (inside the update pass, all together).
        round(Ran::Replayed, false);
        assert_eq!(cache.len(), N, "no instance was added: each had its own");
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at) as usize, 2 * N, "every launch ran once");
        assert_eq!(
            cache.stats(),
            GraphStats {
                replays: N as u64,
                records: N as u64,
                rerecords: 0,
                directs: 0,
                ..Default::default()
            }
        );
    }

    /// A run inside `submit_marked`: a refused marker comes before any recording or replay.
    #[test]
    fn a_busy_marker_ring_refuses_the_run_before_it_records_or_replays() {
        let gpu = FakeGpu::new();
        gpu.define("addv", |_, _, _| Ok(()));
        let lanes = crate::open_shared_lanes(
            &gpu,
            &[(
                "lane",
                StreamOptions {
                    markers: 1,
                    ..StreamOptions::default()
                },
            )],
        )
        .unwrap();
        let lane = lanes.pool.lane(euhedral_graph::LaneId(0)).unwrap().clone();
        let module = FakeModule::from_source(&gpu, "addv", &Default::default()).unwrap();
        let kernel = module.kernel("addv").unwrap();
        let at = gpu.alloc(4);
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
        let ((ran, ()), _marker) = lane
            .submit_marked(|_| {
                cache
                    .run(&gpu, &lane, KEY, &mut b, &mut hold)
                    .map(|r| (r, ()))
            })
            .unwrap();
        assert_eq!(ran, Ran::Replayed);
        let refused = lane.submit_marked(|_| {
            cache
                .run(&gpu, &lane, KEY, &mut b, &mut hold)
                .map(|r| (r, ()))
        });
        assert!(matches!(refused, Err(GpuError::Busy)));
        assert_eq!(cache.stats().replays, 1, "nothing more was replayed");
        gpu.run_until_idle();
        let (r, _) = lane
            .submit_marked(|_| {
                cache
                    .run(&gpu, &lane, KEY, &mut b, &mut hold)
                    .map(|r| (r, ()))
            })
            .unwrap();
        assert_eq!(r.0, Ran::Replayed);
    }

    /// A replay orders itself behind the markers it is given, on the device, before its work.
    #[test]
    fn a_replay_orders_itself_behind_its_waits_before_its_work() {
        let gpu = FakeGpu::new();
        gpu.define("addv", |_, _, _| Ok(()));
        let lanes = crate::open_shared_lanes(
            &gpu,
            &[
                ("a", StreamOptions::default()),
                ("b", StreamOptions::default()),
            ],
        )
        .unwrap();
        let (a, b_lane) = (
            lanes.pool.lane(euhedral_graph::LaneId(0)).unwrap().clone(),
            lanes.pool.lane(euhedral_graph::LaneId(1)).unwrap().clone(),
        );
        let module = FakeModule::from_source(&gpu, "addv", &Default::default()).unwrap();
        let kernel = module.kernel("addv").unwrap();
        let at = gpu.alloc(4);
        let cache = SharedGraphCache::<FakeGpu, _>::new();
        let mut hold = GraphHold::new();
        let mut body = body(&kernel, at, 1, 1);
        cache
            .warm(&gpu, &b_lane, KEY, &mut body, &mut hold)
            .unwrap();
        let (_, marker) = a.submit_marked(|_| Ok(())).unwrap();
        cache
            .run_after(&gpu, &b_lane, &[marker], KEY, &mut body, &mut hold)
            .unwrap();
        gpu.run_until_idle();
        let log = gpu.log();
        let wait = log
            .iter()
            .rposition(|op| matches!(op, crate::fake::FakeOp::Await { lane: 1, .. }))
            .expect("lane b waited");
        let launch = log
            .iter()
            .rposition(|op| matches!(op, crate::fake::FakeOp::Launch { lane: 1, .. }))
            .expect("the replay's launch");
        assert!(wait < launch, "{log:?}");
    }

    /// The aging period is validated at construction: zero is refused and names the rejected value.
    #[test]
    fn with_capacity_and_age_out_refuses_zero_uses() {
        let err = SharedGraphCache::<FakeGpu, u32>::with_capacity_and_age_out(8, 0).unwrap_err();
        assert!(
            matches!(&err, GpuError::Invalid(msg) if msg.contains('0')),
            "{err:?}"
        );
        let one = SharedGraphCache::<FakeGpu, u32>::with_capacity_and_age_out(8, 1).unwrap();
        assert_eq!(one.failed_age_out_uses(), 1);
        let default = SharedGraphCache::<FakeGpu, u32>::new();
        assert_eq!(default.failed_age_out_uses(), DEFAULT_FAILED_AGE_OUT_USES);
    }

    /// An unrecordable key stays unrecordable before the aging period elapses, then ages out, reports the age-out in
    /// `GraphStats`, and records again.
    #[test]
    fn an_unrecordable_key_ages_out_after_the_configured_uses_and_records_again() {
        const AGE_OUT: u64 = 4;
        let (gpu, lane, kernel, at) = rig();
        let cache =
            SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT)
                .unwrap();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);

        // First sighting runs directly; the next MAX_FAILED_RECORDINGS fail and mark KEY unrecordable.
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        for _ in 0..MAX_FAILED_RECORDINGS {
            gpu.fail_next_recording();
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
        }
        let stats = cache.stats();
        assert_eq!(
            (stats.unrecordable_keys, stats.aged_out_unrecordable),
            (1, 0)
        );

        // Before AGE_OUT cache uses elapse, KEY stays unrecordable and does not attempt to record.
        for _ in 0..AGE_OUT {
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
            let stats = cache.stats();
            assert_eq!(stats.aged_out_unrecordable, 0);
            assert_eq!(stats.records, 0);
        }

        // After AGE_OUT uses have completed, the next run ages the mark out and records KEY.
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        );
        let stats = cache.stats();
        assert_eq!(stats.unrecordable_keys, 1);
        assert_eq!(stats.aged_out_unrecordable, 1);
        assert_eq!(stats.records, 1);
        assert_eq!(stats.replays, 1);

        gpu.run_until_idle();
        assert_eq!(
            word(&gpu, at),
            (1 + MAX_FAILED_RECORDINGS + AGE_OUT + 2) as u32,
            "every unit ran exactly once"
        );
    }

    /// Once aged out, a key receives a full fresh set of recording attempts (and other keys' replays advance the use count).
    #[test]
    fn an_aged_out_key_gets_a_fresh_set_of_recording_attempts_and_can_become_unrecordable_again() {
        const AGE_OUT: u64 = 4;
        const OTHER: (u16, u32, u64) = (2, 0, 9);
        let (gpu, lane, kernel, at) = rig();
        let cache =
            SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT)
                .unwrap();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);

        assert_eq!(
            cache.warm(&gpu, &lane, OTHER, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        for _ in 0..MAX_FAILED_RECORDINGS {
            gpu.fail_next_recording();
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
        }
        assert_eq!(cache.stats().unrecordable_keys, 1);
        assert_eq!(cache.stats().aged_out_unrecordable, 0);

        // 3 replays of OTHER are not enough to age out KEY (3 < AGE_OUT).
        for _ in 0..(AGE_OUT - 1) {
            assert_eq!(
                cache.run(&gpu, &lane, OTHER, &mut b, &mut hold).unwrap(),
                Ran::Replayed
            );
        }
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct,
            "still unrecordable after AGE_OUT - 1 uses"
        );
        assert_eq!(cache.stats().aged_out_unrecordable, 0);

        // That direct run of KEY was the AGE_OUT-th use since the mark: KEY now gets a full fresh set of attempts.
        for attempt in 1..=MAX_FAILED_RECORDINGS {
            gpu.fail_next_recording();
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
            let stats = cache.stats();
            assert_eq!(stats.failed_records, MAX_FAILED_RECORDINGS + attempt);
            assert_eq!(stats.aged_out_unrecordable, 1);
            assert_eq!(
                stats.unrecordable_keys,
                1 + u64::from(attempt == MAX_FAILED_RECORDINGS),
                "attempt {attempt} should only mark unrecordable on the bound"
            );
        }

        // Advance AGE_OUT uses via OTHER replays; KEY ages out a second time and succeeds.
        for _ in 0..AGE_OUT {
            assert_eq!(
                cache.run(&gpu, &lane, OTHER, &mut b, &mut hold).unwrap(),
                Ran::Replayed
            );
        }
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
        let stats = cache.stats();
        assert_eq!(stats.unrecordable_keys, 2);
        assert_eq!(stats.aged_out_unrecordable, 2);
        assert_eq!(stats.records, 2);
    }

    /// A marked key whose free instance changes shape stays unrecordable before aging out, and re-records once aged out.
    #[test]
    fn an_unrecordable_key_with_a_stale_instance_ages_out_and_rerecords_when_its_shape_changes() {
        const AGE_OUT: u64 = 3;
        const KEY_A: (u16, u32, u64) = (1, 0, 1);
        const KEY_B: (u16, u32, u64) = (1, 0, 2);
        let (gpu, lane, kernel, at) = rig();
        let cache =
            SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT)
                .unwrap();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);

        // KEY_A: only 2 uses elapse (< AGE_OUT) before shape changes -> still unrecordable, instance discarded.
        cache.warm(&gpu, &lane, KEY_A, &mut b, &mut hold).unwrap();
        assert!(
            cache
                .sightings
                .mark_unrecordable(tag_of(&KEY_A), cache.uses())
                .newly_unrecordable
        );
        for _ in 0..(AGE_OUT - 1) {
            assert_eq!(
                cache.run(&gpu, &lane, KEY_A, &mut b, &mut hold).unwrap(),
                Ran::Replayed
            );
        }
        b.launches = 3;
        assert_eq!(
            cache.run(&gpu, &lane, KEY_A, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        assert!(!cache.contains(&KEY_A));
        assert_eq!(cache.stats().aged_out_unrecordable, 0);
        assert_eq!(cache.stats().rerecords, 0);

        // KEY_B: AGE_OUT uses elapse before shape changes -> ages out and re-records.
        b.launches = 2;
        cache.warm(&gpu, &lane, KEY_B, &mut b, &mut hold).unwrap();
        assert!(
            cache
                .sightings
                .mark_unrecordable(tag_of(&KEY_B), cache.uses())
                .newly_unrecordable
        );
        for _ in 0..AGE_OUT {
            assert_eq!(
                cache.run(&gpu, &lane, KEY_B, &mut b, &mut hold).unwrap(),
                Ran::Replayed
            );
        }
        b.launches = 3;
        assert_eq!(
            cache.run(&gpu, &lane, KEY_B, &mut b, &mut hold).unwrap(),
            Ran::Rerecorded
        );
        assert_eq!(
            cache.run(&gpu, &lane, KEY_B, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        );
        assert_eq!(cache.stats().aged_out_unrecordable, 1);
        assert_eq!(cache.stats().rerecords, 1);
    }

    /// Cleared and aged-out slots in the failed-recordings table are reused across many more keys than the table has slots.
    #[test]
    fn cleared_and_aged_out_failed_slots_are_reused_across_more_keys_than_the_table_holds() {
        // Part 1: cleared slots from succeeded recordings are reused across 64 distinct keys in an 8-slot table.
        let sightings = Sightings::new(8, 100);
        for key in 0..64u64 {
            let tag = tag_of(&(1u16, 0u32, key));
            assert_eq!(sightings.failed_recording(tag, 1).count, 1);
            assert_eq!(sightings.failed_recording(tag, 1).count, 2);
            sightings.recorded(tag);
        }

        // Part 2: aged-out unrecordable slots are reused across 40 keys in an 8-slot failed table (capacity 2 * 4 = 8).
        const AGE_OUT: u64 = 4;
        const HELPER: (u16, u32, u64) = (9, 9, 9);
        const TOTAL_KEYS: u64 = 40;
        let (gpu, lane, kernel, at) = rig();
        let cache = SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(2, AGE_OUT).unwrap();
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        cache.warm(&gpu, &lane, HELPER, &mut b, &mut hold).unwrap();

        for batch_start in (0..TOTAL_KEYS).step_by(4) {
            for k in batch_start..(batch_start + 4) {
                let key = (1u16, 0u32, k);
                // First sighting direct, then MAX_FAILED_RECORDINGS consecutive failures.
                assert_eq!(
                    cache.run(&gpu, &lane, key, &mut b, &mut hold).unwrap(),
                    Ran::Direct
                );
                for _ in 0..MAX_FAILED_RECORDINGS {
                    gpu.fail_next_recording();
                    assert_eq!(
                        cache.run(&gpu, &lane, key, &mut b, &mut hold).unwrap(),
                        Ran::Direct
                    );
                }
            }
            // Advance AGE_OUT uses so every unrecordable entry in the batch can be reused by the next batch.
            for _ in 0..AGE_OUT {
                assert_eq!(
                    cache.run(&gpu, &lane, HELPER, &mut b, &mut hold).unwrap(),
                    Ran::Replayed
                );
            }
        }
        let stats = cache.stats();
        assert_eq!(stats.failed_records, TOTAL_KEYS * MAX_FAILED_RECORDINGS);
        assert_eq!(stats.unrecordable_keys, TOTAL_KEYS);
        assert!(
            stats.aged_out_unrecordable >= TOTAL_KEYS - 8,
            "expired slots beyond the 8-slot table must be reclaimed: {stats:?}"
        );

        // Warming every key after aging out succeeds and flushes any remaining expired unrecordable slots.
        for k in 0..TOTAL_KEYS {
            let key = (1u16, 0u32, k);
            assert_eq!(
                cache.warm(&gpu, &lane, key, &mut b, &mut hold).unwrap(),
                Ran::Recorded
            );
        }
        assert_eq!(cache.stats().aged_out_unrecordable, TOTAL_KEYS);
    }

    /// Deadline-bounded round barrier for multi-threaded `Sightings` tests.
    struct RoundGate {
        state: Mutex<(usize, usize)>,
        ready: Condvar,
        parties: usize,
        aborted: AtomicBool,
    }

    impl RoundGate {
        fn new(parties: usize) -> Self {
            Self {
                state: Mutex::new((0, 0)),
                ready: Condvar::new(),
                parties,
                aborted: AtomicBool::new(false),
            }
        }

        fn abort(&self) {
            self.aborted.store(true, Ordering::Release);
            let _guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            self.ready.notify_all();
        }

        fn wait(&self, round: usize) -> bool {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            let epoch = guard.1;
            guard.0 += 1;
            if guard.0 == self.parties {
                guard.0 = 0;
                guard.1 += 1;
                self.ready.notify_all();
                return !self.aborted.load(Ordering::Acquire);
            }
            #[cfg(not(miri))]
            let deadline = Instant::now() + Duration::from_secs(10);
            while guard.1 == epoch {
                if self.aborted.load(Ordering::Acquire) {
                    return false;
                }
                #[cfg(not(miri))]
                {
                    let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                        self.aborted.store(true, Ordering::Release);
                        self.ready.notify_all();
                        panic!("round {round}: peer threads never reached the round gate");
                    };
                    let (next, _) = self
                        .ready
                        .wait_timeout(guard, rem)
                        .unwrap_or_else(|e| e.into_inner());
                    guard = next;
                }
                #[cfg(miri)]
                {
                    let _ = round;
                    guard = self.ready.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
            }
            !self.aborted.load(Ordering::Acquire)
        }
    }

    struct AbortOnDrop<'a>(&'a RoundGate);
    impl Drop for AbortOnDrop<'_> {
        fn drop(&mut self) {
            if thread::panicking() {
                self.0.abort();
            }
        }
    }

    /// Counts how many slots in `sightings.failed` currently hold a non-empty entry for `tag`.
    fn slots_for(sightings: &Sightings, tag: u64) -> usize {
        let key_tag = fold_tag(tag);
        sightings
            .failed
            .iter()
            .filter(|slot| {
                let Some(snap) = slot.read_bounded(Ordering::Acquire, MAX_READ_RETRIES) else {
                    return false;
                };
                state_of(snap.word) != STATE_EMPTY && tag_of_word(snap.word) == key_tag
            })
            .count()
    }

    /// Deterministic white-box interleavings proving a key can never persist in two slots of its probe window, lose a
    /// failure count, double-count `unrecordable_keys`, or lose/double-count `aged_out_unrecordable`.
    #[test]
    fn duplicate_slot_race_keeps_one_slot_and_counts_every_failure() {
        const AGE_OUT: u64 = 4;
        // All three tags hash to start = 0 in an 8-slot table while remaining distinct after folding.
        const OTHER_A: u64 = 8;
        const TARGET: u64 = 16;
        const OTHER_B: u64 = 24;

        // Case 1: slot 0 holds OTHER_A while thread 1 scans and picks slot 1; before thread 1's claim, OTHER_A is
        // cleared and thread 2 inserts TARGET into slot 0. Thread 1 must retract slot 1 and increment slot 0 to 2.
        {
            let s = Sightings::new(8, AGE_OUT);
            assert_eq!(s.failed_recording(OTHER_A, 1).count, 1);
            let mut fired = false;
            let out = s.failed_recording_inner(TARGET, 1, |chosen_step| {
                if !fired {
                    fired = true;
                    assert_eq!(chosen_step, 1);
                    s.recorded(OTHER_A);
                    let r2 = s.failed_recording(TARGET, 1);
                    assert_eq!(r2.count, 1);
                    assert!(!r2.newly_unrecordable);
                }
            });
            assert!(fired);
            assert_eq!(out.count, 2, "both failures must accumulate on one slot");
            assert!(!out.newly_unrecordable);
            assert_eq!(out.aged_out, 0);
            assert_eq!(slots_for(&s, TARGET), 1, "TARGET must occupy only one slot");
            let third = s.failed_recording(TARGET, 1);
            assert_eq!(third.count, MAX_FAILED_RECORDINGS);
            assert!(third.newly_unrecordable);
            assert_eq!(s.is_unrecordable(TARGET, 1 + AGE_OUT), (false, 1));
        }

        // Case 2: same slot-0 free race for mark_unrecordable -- newly_unrecordable is counted once and TARGET ages out once.
        {
            let s = Sightings::new(8, AGE_OUT);
            assert_eq!(s.failed_recording(OTHER_A, 1).count, 1);
            let mut fired = false;
            let out = s.mark_unrecordable_inner(TARGET, 1, |chosen_step| {
                if !fired {
                    fired = true;
                    assert_eq!(chosen_step, 1);
                    s.recorded(OTHER_A);
                    let m2 = s.mark_unrecordable(TARGET, 1);
                    assert!(m2.newly_unrecordable);
                }
            });
            assert!(fired);
            assert!(!out.newly_unrecordable, "already marked by slot-0 winner");
            assert_eq!(out.aged_out, 0);
            assert_eq!(slots_for(&s, TARGET), 1);
            assert_eq!(s.is_unrecordable(TARGET, 1 + AGE_OUT), (false, 1));
        }

        // Case 3: reverse order -- thread 1 picked empty slot 0 and paused, while TARGET settled as unrecordable in
        // slot 1 without touching slot 0. Thread 1's verification scan must see slot 1, retract slot 0, and return already
        // unrecordable without double-counting.
        {
            let s = Sightings::new(8, AGE_OUT);
            let mut fired = false;
            let out = s.failed_recording_inner(TARGET, 1, |chosen_step| {
                if !fired {
                    fired = true;
                    assert_eq!(chosen_step, 0);
                    let planted = pack_word(STATE_UNRECORDABLE, fold_tag(TARGET));
                    assert!(s.failed[1].try_update(0, planted, 1).is_some());
                }
            });
            assert!(fired);
            assert_eq!(out.count, MAX_FAILED_RECORDINGS);
            assert!(!out.newly_unrecordable);
            assert_eq!(out.aged_out, 0);
            assert_eq!(slots_for(&s, TARGET), 1);
            let slot0 = s.failed[0]
                .read_bounded(Ordering::Acquire, MAX_READ_RETRIES)
                .unwrap();
            assert_eq!(state_of(slot0.word), STATE_EMPTY);
            assert_eq!(s.is_unrecordable(TARGET, 1 + AGE_OUT), (false, 1));
        }

        // Case 4: thread 1 claims slot 1 by reclaiming an expired unrecordable OTHER_B, then retracts slot 1 because
        // TARGET appeared at slot 0 -- the reclaimed OTHER_B age-out is preserved and counted exactly once.
        {
            let s = Sightings::new(8, AGE_OUT);
            assert_eq!(s.failed_recording(OTHER_A, 1 + AGE_OUT).count, 1);
            // Plant expired UNRECORDABLE(OTHER_B) in slot 1 (stamp = 1, expired at 1 + AGE_OUT).
            let expired_b = pack_word(STATE_UNRECORDABLE, fold_tag(OTHER_B));
            assert!(s.failed[1].try_update(0, expired_b, 1).is_some());
            let mut fired = false;
            let out = s.failed_recording_inner(TARGET, 1 + AGE_OUT, |chosen_step| {
                if !fired {
                    fired = true;
                    assert_eq!(chosen_step, 1);
                    s.recorded(OTHER_A);
                    let r2 = s.failed_recording(TARGET, 1 + AGE_OUT);
                    assert_eq!(r2.count, 1);
                    assert_eq!(r2.aged_out, 0);
                }
            });
            assert!(fired);
            assert_eq!(out.count, 2);
            assert_eq!(out.aged_out, 1, "expired OTHER_B age-out must not be lost");
            assert_eq!(slots_for(&s, TARGET), 1);
            assert_eq!(slots_for(&s, OTHER_B), 0);
        }
    }

    /// Concurrent threads clearing slot 0 while failing another key on the same probe window never leave duplicate slots
    /// or lose failure counts.
    #[test]
    fn concurrent_slot_zero_churn_and_failed_recordings_never_duplicate_or_lose_counts() {
        const AGE_OUT: u64 = 4;
        const OTHER: u64 = 8;
        const TARGET: u64 = 16;
        let rounds = if cfg!(miri) { 5 } else { 2_000 };
        let tables: Vec<Sightings> = (0..rounds)
            .map(|_| {
                let s = Sightings::new(8, AGE_OUT);
                assert_eq!(s.failed_recording(OTHER, 1).count, 1);
                s
            })
            .collect();
        let gate = RoundGate::new(4);
        let outcomes: Vec<Vec<FailedOutcome>> = thread::scope(|scope| {
            let _abort = AbortOnDrop(&gate);
            let h_clear = scope.spawn(|| {
                let _abort = AbortOnDrop(&gate);
                for (round, table) in tables.iter().enumerate() {
                    if !gate.wait(round) {
                        break;
                    }
                    table.recorded(OTHER);
                }
            });
            let handles: Vec<_> = (0..3)
                .map(|_| {
                    scope.spawn(|| {
                        let _abort = AbortOnDrop(&gate);
                        let mut out = Vec::with_capacity(rounds);
                        for (round, table) in tables.iter().enumerate() {
                            if !gate.wait(round) {
                                break;
                            }
                            out.push(table.failed_recording(TARGET, 1));
                        }
                        out
                    })
                })
                .collect();
            h_clear.join().unwrap();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (round, table) in tables.iter().enumerate() {
            assert_eq!(
                slots_for(table, TARGET),
                1,
                "round {round}: TARGET must occupy exactly one slot"
            );
            let mut counts: Vec<u64> = outcomes.iter().map(|r| r[round].count).collect();
            counts.sort_unstable();
            assert_eq!(counts, [1, 2, 3], "round {round}: lost or duplicated count");
            let newly: u64 = outcomes
                .iter()
                .map(|r| u64::from(r[round].newly_unrecordable))
                .sum();
            assert_eq!(
                newly, 1,
                "round {round}: newly_unrecordable must count once"
            );
            assert_eq!(
                table.is_unrecordable(TARGET, 1 + AGE_OUT),
                (false, 1),
                "round {round}: TARGET must age out once"
            );
        }
    }

    /// Reusing a single slot past 1024 cycles never prematurely expires a fresh entry, never bricks expiration, and
    /// rejects stale writers from earlier epochs.
    #[test]
    fn slot_reuse_past_generation_wraparound_never_bricks_or_prematurely_expires() {
        const AGE_OUT: u64 = 4;
        const CYCLES: u64 = 1_500;
        const KEY_A: u64 = 8;
        const KEY_B: u64 = 16;

        let s = Sightings::new(8, AGE_OUT);
        let initial_seq = s.failed[0]
            .read_bounded(Ordering::Acquire, MAX_READ_RETRIES)
            .unwrap()
            .seq;
        let mut stale_seq_at_zero = None;

        for cycle in 0..CYCLES {
            let key = if cycle % 2 == 0 { KEY_A } else { KEY_B };
            let now = 1 + cycle * AGE_OUT;
            let marked = s.mark_unrecordable(key, now);
            assert!(
                marked.newly_unrecordable,
                "cycle {cycle}: mark should succeed"
            );
            assert_eq!(marked.aged_out, 0, "cycle {cycle}: slot was already empty");
            if cycle == 0 {
                stale_seq_at_zero = Some(
                    s.failed[0]
                        .read_bounded(Ordering::Acquire, MAX_READ_RETRIES)
                        .unwrap()
                        .seq,
                );
            }
            assert_eq!(
                s.is_unrecordable(key, now),
                (true, 0),
                "cycle {cycle}: fresh entry must not prematurely expire"
            );
            assert_eq!(
                s.is_unrecordable(key, now + AGE_OUT - 1),
                (true, 0),
                "cycle {cycle}: entry must remain unrecordable before AGE_OUT"
            );
            assert_eq!(
                s.is_unrecordable(key, now + AGE_OUT),
                (false, 1),
                "cycle {cycle}: expired entry must still age out"
            );

            // After 600 reuse cycles (mid-wraparound window for a 10-bit counter), a stale writer holding an earlier
            // sequence number must fail its update without touching the slot.
            if cycle == 600 {
                let fresh_now = now + AGE_OUT + 1;
                assert!(s.mark_unrecordable(KEY_A, fresh_now).newly_unrecordable);
                let stale_word = pack_word(STATE_UNRECORDABLE, fold_tag(KEY_B));
                assert!(
                    s.failed[0].try_update(initial_seq, stale_word, 1).is_none(),
                    "stale writer from epoch 0 must be rejected"
                );
                assert!(
                    s.failed[0]
                        .try_update(stale_seq_at_zero.unwrap(), stale_word, 1)
                        .is_none(),
                    "stale writer from cycle 0 must be rejected"
                );
                assert_eq!(s.is_unrecordable(KEY_A, fresh_now), (true, 0));
                assert_eq!(s.is_unrecordable(KEY_A, fresh_now + AGE_OUT), (false, 1));
            }
        }
    }

    /// When an expired unrecordable slot is concurrently reclaimed or cleared between `check_unrecordable`'s word and
    /// stamp loads, `check_unrecordable` re-reads the fresh slot instead of falsely returning `unrecordable = true`.
    #[test]
    fn check_unrecordable_re_reads_slot_when_expired_entry_is_concurrently_reclaimed() {
        const AGE_OUT: u64 = 4;
        const KEY_A: u64 = 8;
        const OTHER: u64 = 16;

        // Subcase 1: another key reclaims the expired slot for OTHER between word load and stamp load.
        {
            let s = Sightings::new(8, AGE_OUT);
            assert!(s.mark_unrecordable(KEY_A, 1).newly_unrecordable);
            let mut fired = false;
            let key_tag = fold_tag(KEY_A);
            let (unrecordable, aged_out) = s.check_unrecordable_inner(KEY_A, 1 + AGE_OUT, |word| {
                if !fired && state_of(word) == STATE_UNRECORDABLE && tag_of_word(word) == key_tag {
                    fired = true;
                    let out = s.failed_recording(OTHER, 1 + AGE_OUT);
                    assert_eq!(out.count, 1);
                    assert_eq!(out.aged_out, 1);
                }
            });
            assert!(fired);
            assert!(
                !unrecordable,
                "reclaimed expired slot must not report unrecordable = true"
            );
            assert_eq!(aged_out, 0, "reclaimer already counted the age-out");
        }

        // Subcase 2: another reader clears the expired slot between word load and stamp load.
        {
            let s = Sightings::new(8, AGE_OUT);
            assert!(s.mark_unrecordable(KEY_A, 1).newly_unrecordable);
            let mut fired = false;
            let key_tag = fold_tag(KEY_A);
            let (unrecordable, aged_out) = s.check_unrecordable_inner(KEY_A, 1 + AGE_OUT, |word| {
                if !fired && state_of(word) == STATE_UNRECORDABLE && tag_of_word(word) == key_tag {
                    fired = true;
                    assert_eq!(s.is_unrecordable(KEY_A, 1 + AGE_OUT), (false, 1));
                }
            });
            assert!(fired);
            assert!(!unrecordable);
            assert_eq!(aged_out, 0);
        }
    }

    /// Concurrent threads hitting one expired unrecordable key age it out and count the age-out exactly once.
    #[test]
    fn concurrent_age_out_of_one_unrecordable_key_counts_once() {
        const THREADS: usize = 4;
        const AGE_OUT: u64 = 4;
        let rounds = if cfg!(miri) { 5 } else { 2_000 };
        let key = tag_of(&KEY);
        let tables: Vec<Sightings> = (0..rounds)
            .map(|_| {
                let s = Sightings::new(16, AGE_OUT);
                assert!(s.mark_unrecordable(key, 1).newly_unrecordable);
                s
            })
            .collect();
        let gate = RoundGate::new(THREADS);
        let results: Vec<Vec<(u64, u64)>> = thread::scope(|scope| {
            let _abort = AbortOnDrop(&gate);
            let handles: Vec<_> = (0..THREADS)
                .map(|_| {
                    scope.spawn(|| {
                        let _abort = AbortOnDrop(&gate);
                        let mut out = Vec::with_capacity(rounds);
                        for (round, table) in tables.iter().enumerate() {
                            if !gate.wait(round) {
                                break;
                            }
                            out.push(table.see(key, 1 + AGE_OUT));
                        }
                        out
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for round in 0..rounds {
            let mut total_aged = 0u64;
            for thread in &results {
                let (flags, aged) = thread[round];
                assert_eq!(
                    flags & UNRECORDABLE,
                    0,
                    "round {round}: expired key must not read as unrecordable"
                );
                total_aged += aged;
            }
            assert_eq!(
                total_aged, 1,
                "round {round}: age-out must be counted exactly once across racing threads"
            );
        }
    }

    /// A library-work key that ages out is re-detected by the host-only probe without attempting a device capture and
    /// keeps running directly on every unit.
    #[test]
    fn a_library_work_key_that_ages_out_reprobes_without_capturing() {
        const AGE_OUT: u64 = 3;
        let (gpu, lane, kernel, at) = rig();
        let cache =
            SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT)
                .unwrap();
        let mut hold = GraphHold::new();
        let mut b = Library {
            inner: body(&kernel, at, 1, 1),
            library: true,
        };
        // Sighting 1: direct (first sighting); sighting 2: probe detects raw_stream() and marks unrecordable.
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        assert_eq!(cache.stats().unrecordable_keys, 1);
        assert_eq!(cache.stats().aged_out_unrecordable, 0);

        // Next AGE_OUT runs stay unrecordable; then the following run ages out, re-probes, and re-marks without capture.
        for _ in 0..AGE_OUT {
            assert_eq!(
                cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
        }
        assert_eq!(cache.stats().aged_out_unrecordable, 0);
        // Arm a capture failure: if the cache attempted a device capture instead of probing, failed_records would rise.
        gpu.fail_next_recording();
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        let stats = cache.stats();
        assert_eq!(stats.aged_out_unrecordable, 1);
        assert_eq!(stats.unrecordable_keys, 2);
        assert_eq!(stats.failed_records, 0);
        assert_eq!(stats.records, 0);
        assert!(cache.is_empty());
        gpu.run_until_idle();
        assert_eq!(word(&gpu, at), (2 + AGE_OUT + 1) as u32);
    }
}
