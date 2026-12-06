//! The instances of recorded graphs, pooled by key, for any number of threads to take, use and give back without a lock.
//!
//! A recorded graph is used by one thread at a time (its executable takes new arguments and launches), so a key that
//! several threads run at once needs several instances of its graph. The pool is a fixed set-associative table of slots
//! partitioned into sets of at most `WAY` (8) slots (one set of `capacity` slots when `capacity <= WAY`); a thread that
//! wants the graph of a key *takes* a free instance from that key's home set by one compare-and-set, and a thread that
//! finds none does not wait for another's: it *reserves* a slot in the same set, records an instance of its own, and
//! puts it in the pool for the next. `take`, `reserve`, `contains`, and `len` all run in `O(1)` time independent of
//! total pool capacity. Nothing spins and nothing allocates after the table is made: a slot's contents move in and out
//! of it.
//!
//! The state any thread may touch is one word per slot, `(tag << 2) | state`, and one stamp, and only that:
//! - **`EMPTY`** (the word is 0): no instance, free to reserve.
//! - **`FREE`**: an instance of the key whose hash is `tag` is in the slot, and nobody uses it.
//! - **`BUSY`**: a thread owns the slot and uses its instance (tag says which key).
//! - **`RECORDING`**: a thread owns the slot and is recording the instance that will be put in it. The key is not there
//!   yet: it does not count as present.
//!
//! Only the owner touches a slot's cell, and it hands the slot on with a release store of the new word; a thread that
//! takes a slot does so by a compare-and-set that acquires that store, so the cell's contents are ordered between owners.
//!
//! A tag is a hash of the key, so a tag match is confirmed against the key once the slot is taken; the slot is given back
//! at once when it does not match. A scan therefore never blocks another thread on a slot it does not want, except for
//! the instant between its two stores.
//!
//! **Eviction is per-set approximately least recently used**, as Java's `MAX_CAPTURES` map is least recently used (and
//! globally across the whole table when `capacity <= WAY`): each slot keeps the tick of its last take, and a full set
//! evicts the free instance in that set with the oldest one. The tick is a coarse clock that advances only when an
//! instance is filled, so a take costs a read and a store, nothing shared is read-modify-written per run. An instance in
//! use is never evicted.

#![allow(
    unsafe_code,
    reason = "a slot's cell is accessed only by the thread that owns the slot, which the slot's word orders"
)]

use std::fmt;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::mem::forget;
use std::ops::Range;

use euhedral_hashing::hasher_api::mix;

use crate::sync::{AtomicU64, AtomicUsize, Ordering, UnsafeCell};

/// Maximum slots per associative set. Every `take`, `reserve`, and `contains` touches only a key's home set.
const WAY: usize = 8;

const EMPTY: u64 = 0;
const FREE: u64 = 1;
const BUSY: u64 = 2;
const RECORDING: u64 = 3;
const STATE: u64 = 3;

/// The tag of `key`: 62 bits of its hash.
pub(crate) fn tag_of<K: Hash>(key: &K) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish() >> 2
}

fn word(tag: u64, state: u64) -> u64 {
    (tag << 2) | state
}

struct Slot<K, T> {
    word: AtomicU64,
    /// The tick of the last take or fill: the least recent free slot in the set is the one a full set evicts. Not an
    /// ordering: only a hint, so relaxed.
    stamp: AtomicU64,
    cell: UnsafeCell<Option<(K, T)>>,
}

/// A fixed set-associative table of instances, by key.
pub(crate) struct InstancePool<K, T> {
    slots: Box<[Slot<K, T>]>,
    set_count: usize,
    base_way: usize,
    extra_sets: usize,
    /// Non-empty slots (in use, free, or recording). Updated only on `EMPTY <-> RECORDING/BUSY` transitions.
    live: AtomicUsize,
    clock: AtomicU64,
}

// SAFETY: a slot's cell is accessed only by the thread that owns the slot (its word says BUSY or RECORDING, and the
// thread that made it so by compare-and-set), and ownership passes by release/acquire on the word; the contents move
// between threads, so they must be `Send`.
unsafe impl<K: Send, T: Send> Sync for InstancePool<K, T> {}

impl<K, T> fmt::Debug for InstancePool<K, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InstancePool")
            .field("slots", &self.slots.len())
            .field("sets", &self.set_count)
            .finish()
    }
}

/// A taken instance. It is the slot's owner: dropped, it frees the slot (also when the thread unwinds).
pub(crate) struct Lease<'a, K, T> {
    pool: &'a InstancePool<K, T>,
    index: usize,
    tag: u64,
}

impl<K, T> Lease<'_, K, T> {
    /// The instance.
    pub(crate) fn get(&mut self) -> &mut T {
        // SAFETY: this lease owns the slot, and holds the instance in it.
        self.pool.slots[self.index].cell.with_mut(|cell| unsafe {
            &mut (*cell)
                .as_mut()
                .expect("a leased slot holds its instance")
                .1
        })
    }

    /// Drops the instance instead of putting it back (it is not fit for another run).
    pub(crate) fn discard(self) {
        // SAFETY: this lease owns the slot.
        let old = self.pool.slots[self.index]
            .cell
            .with_mut(|cell| unsafe { (*cell).take() });
        // Decrement before publishing EMPTY so a thread claiming the freed slot cannot push `live` above capacity.
        self.pool.live.fetch_sub(1, Ordering::Relaxed);
        self.pool.slots[self.index]
            .word
            .store(EMPTY, Ordering::Release);
        forget(self);
        drop(old);
    }
}

impl<K, T> Drop for Lease<'_, K, T> {
    fn drop(&mut self) {
        self.pool.slots[self.index]
            .word
            .store(word(self.tag, FREE), Ordering::Release);
    }
}

/// A slot reserved to record an instance in: given back empty when dropped.
pub(crate) struct Reservation<'a, K, T> {
    pool: &'a InstancePool<K, T>,
    index: usize,
    tag: u64,
    filled: bool,
}

impl<K, T> Reservation<'_, K, T> {
    /// Puts the recorded instance in the pool, free.
    pub(crate) fn fill(mut self, key: K, value: T) {
        // SAFETY: this reservation owns the slot.
        let put = |cell: *mut Option<(K, T)>| unsafe { *cell = Some((key, value)) };
        self.pool.slots[self.index].cell.with_mut(put);
        self.filled = true;
        self.pool.advance(self.index);
        self.pool.slots[self.index]
            .word
            .store(word(self.tag, FREE), Ordering::Release);
    }
}

impl<K, T> Drop for Reservation<'_, K, T> {
    fn drop(&mut self) {
        if !self.filled {
            // SAFETY: this reservation owns the slot.
            let old = self.pool.slots[self.index]
                .cell
                .with_mut(|cell| unsafe { (*cell).take() });
            // Decrement before publishing EMPTY so a thread claiming the freed slot cannot push `live` above capacity.
            self.pool.live.fetch_sub(1, Ordering::Relaxed);
            self.pool.slots[self.index]
                .word
                .store(EMPTY, Ordering::Release);
            drop(old);
        }
    }
}

impl<K, T> InstancePool<K, T> {
    /// A take marks its slot with the current tick: a read of the clock and a store to the slot, no read-modify-write on
    /// anything shared. The clock advances when an instance is filled (a recording, which is rare), so instances used since
    /// the last fill share a tick and ties go to the scan order: the choice of a victim is approximately least recently
    /// used, and a wrong choice only records an instance again.
    fn touch(&self, index: usize) {
        let tick = self.clock.load(Ordering::Relaxed);
        self.slots[index].stamp.store(tick, Ordering::Relaxed);
    }

    /// A fill advances the clock and marks its slot with the new tick.
    fn advance(&self, index: usize) {
        let tick = self.clock.fetch_add(1, Ordering::Relaxed) + 1;
        self.slots[index].stamp.store(tick, Ordering::Relaxed);
    }

    /// Maps `tag` uniformly onto `0..self.set_count` via multiply-high (no division).
    fn set_index(&self, tag: u64) -> usize {
        let mixed = mix(tag);
        ((u128::from(mixed) * (self.set_count as u128)) >> 64) as usize
    }

    /// Slot range of set `set` (`1 <= len <= WAY`).
    fn range_of_set(&self, set: usize) -> Range<usize> {
        let start = set * self.base_way + set.min(self.extra_sets);
        let len = self.base_way + usize::from(set < self.extra_sets);
        start..start + len
    }

    /// Home set range for `tag`.
    fn set_range(&self, tag: u64) -> Range<usize> {
        self.range_of_set(self.set_index(tag))
    }
}

impl<K: Copy + Eq, T> InstancePool<K, T> {
    /// A pool of `slots` instances (clamped to at least 1), partitioned into balanced associative sets of at most `WAY`
    /// slots (one set of `capacity` slots when `capacity <= WAY`).
    pub(crate) fn new(slots: usize) -> Self {
        let capacity = slots.max(1);
        let set_count = capacity.div_ceil(WAY);
        let base_way = capacity / set_count;
        let extra_sets = capacity % set_count;
        Self {
            slots: (0..capacity)
                .map(|_| Slot {
                    word: AtomicU64::new(EMPTY),
                    stamp: AtomicU64::new(0),
                    cell: UnsafeCell::new(None),
                })
                .collect(),
            set_count,
            base_way,
            extra_sets,
            live: AtomicUsize::new(0),
            clock: AtomicU64::new(0),
        }
    }

    pub(crate) fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Takes a free instance of `key`, if there is one in its home set (`O(1)`, at most `WAY` slots probed). Never
    /// waits: a slot that is in use is passed over.
    pub(crate) fn take(&self, key: &K, tag: u64) -> Option<Lease<'_, K, T>> {
        self.take_with_hook(key, tag, |_| {})
    }

    fn take_with_hook(
        &self,
        key: &K,
        tag: u64,
        mut on_probe: impl FnMut(usize),
    ) -> Option<Lease<'_, K, T>> {
        let free = word(tag, FREE);
        for index in self.set_range(tag) {
            on_probe(index);
            let slot = &self.slots[index];
            if slot.word.load(Ordering::Acquire) != free {
                continue;
            }
            if slot
                .word
                .compare_exchange(free, word(tag, BUSY), Ordering::AcqRel, Ordering::Relaxed)
                .is_err()
            {
                continue;
            }
            let lease = Lease {
                pool: self,
                index,
                tag,
            };
            // SAFETY: this thread owns the slot.
            let same = slot
                .cell
                .with(|cell| unsafe { matches!(&*cell, Some((k, _)) if k == key) });
            // The tag matched another key: the slot goes back as it was (the lease frees it).
            if same {
                self.touch(index);
                return Some(lease);
            }
        }
        None
    }

    /// Reserves a slot in the home set of `tag` (`O(1)`, bounded by `WAY` slots): an empty one, else the least recently
    /// used free instance in that set (of any key), which goes. `None` when every slot in the set is in use or being
    /// recorded: the caller runs without pooling.
    pub(crate) fn reserve(&self, tag: u64) -> Option<Reservation<'_, K, T>> {
        self.reserve_with_hook(tag, |_| {})
    }

    fn reserve_with_hook(
        &self,
        tag: u64,
        mut on_probe: impl FnMut(usize),
    ) -> Option<Reservation<'_, K, T>> {
        let range = self.set_range(tag);
        let len = range.len();
        // Single pass per attempt over the home set (`<= WAY` slots): claims the first EMPTY slot immediately while
        // tracking the oldest FREE slot for per-set LRU eviction if the set is full. Retries on contention are bounded
        // by `len <= WAY` (each failed claim was another thread's progress).
        for _ in 0..len {
            let mut best: Option<(usize, u64, u64)> = None;
            let mut contended = false;
            for index in range.clone() {
                on_probe(index);
                let slot = &self.slots[index];
                let seen = slot.word.load(Ordering::Acquire);
                if seen == EMPTY {
                    if slot
                        .word
                        .compare_exchange(
                            EMPTY,
                            word(tag, RECORDING),
                            Ordering::AcqRel,
                            Ordering::Relaxed,
                        )
                        .is_ok()
                    {
                        self.live.fetch_add(1, Ordering::Relaxed);
                        return Some(self.reservation(index, tag));
                    }
                    contended = true;
                    continue;
                }
                if seen & STATE != FREE {
                    continue;
                }
                let stamp = slot.stamp.load(Ordering::Relaxed);
                if best.is_none_or(|(_, _, oldest)| stamp < oldest) {
                    best = Some((index, seen, stamp));
                }
            }
            let Some((index, seen, _)) = best else {
                if contended {
                    continue;
                }
                return None;
            };
            let slot = &self.slots[index];
            if slot
                .word
                .compare_exchange(
                    seen,
                    word(tag, RECORDING),
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                )
                .is_ok()
            {
                // Replacing a FREE slot with RECORDING keeps `live` unchanged.
                // Construct the reservation before dropping the evicted value so an unwind in `T::drop` still releases
                // the slot back to EMPTY and decrements `live`.
                let reservation = self.reservation(index, tag);
                // SAFETY: this thread owns the slot.
                let old = slot.cell.with_mut(|cell| unsafe { (*cell).take() });
                drop(old);
                return Some(reservation);
            }
        }
        None
    }

    fn reservation(&self, index: usize, tag: u64) -> Reservation<'_, K, T> {
        Reservation {
            pool: self,
            index,
            tag,
            filled: false,
        }
    }

    /// Whether an instance of the key `tag` names is in its home set (`O(1)`), in use or not, and not still being
    /// recorded (a tag match: a hash collision between two keys is a false yes).
    pub(crate) fn contains(&self, tag: u64) -> bool {
        self.contains_with_hook(tag, |_| {})
    }

    fn contains_with_hook(&self, tag: u64, mut on_probe: impl FnMut(usize)) -> bool {
        for index in self.set_range(tag) {
            on_probe(index);
            let seen = self.slots[index].word.load(Ordering::Acquire);
            if seen != EMPTY && seen & STATE != RECORDING && seen >> 2 == tag {
                return true;
            }
        }
        false
    }

    /// Drops the free instances whose key `keep` refuses; those in use stay for the next call. Returns how many went. A
    /// `keep` that panics leaves its slot free.
    pub(crate) fn retain(&self, keep: impl Fn(&K) -> bool) -> usize {
        let mut dropped = 0;
        for (index, slot) in self.slots.iter().enumerate() {
            let seen = slot.word.load(Ordering::Acquire);
            if seen & STATE != FREE {
                continue;
            }
            let tag = seen >> 2;
            if slot
                .word
                .compare_exchange(seen, word(tag, BUSY), Ordering::AcqRel, Ordering::Relaxed)
                .is_err()
            {
                continue;
            }
            // The lease frees the slot when `keep` unwinds as well as when it keeps the instance.
            let lease = Lease {
                pool: self,
                index,
                tag,
            };
            // SAFETY: this thread owns the slot.
            let kept = slot
                .cell
                .with(|cell| unsafe { matches!(&*cell, Some((k, _)) if keep(k)) });
            if kept {
                drop(lease);
            } else {
                lease.discard();
                dropped += 1;
            }
        }
        dropped
    }

    /// Instances in the pool, in use or not, and those being recorded (`O(1)`).
    pub(crate) fn len(&self) -> usize {
        self.live.load(Ordering::Relaxed)
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../tests/unit/instances.rs"]
mod tests;

/// The pool's handshake under every interleaving the memory model allows.
#[cfg(all(loom, test))]
#[path = "../tests/unit/instances_loom.rs"]
mod loom_tests;
