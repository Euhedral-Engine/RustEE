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
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::Arc;
    use std::sync::atomic::AtomicUsize;

    use super::*;

    fn tag(k: u32) -> u64 {
        tag_of(&k)
    }

    #[test]
    fn an_instance_is_taken_by_its_key_and_goes_back_when_dropped() {
        let pool = InstancePool::<u32, u32>::new(4);
        pool.reserve(tag(7)).unwrap().fill(7, 70);
        assert!(pool.take(&8, tag(8)).is_none(), "another key");
        let mut lease = pool.take(&7, tag(7)).expect("a free instance");
        assert_eq!(*lease.get(), 70);
        assert!(
            pool.take(&7, tag(7)).is_none(),
            "an instance in use is not taken twice"
        );
        *lease.get() = 71;
        drop(lease);
        assert_eq!(*pool.take(&7, tag(7)).unwrap().get(), 71);
        assert_eq!(pool.len(), 1);
    }

    #[test]
    fn a_full_pool_evicts_the_free_instance_that_was_used_least_recently() {
        let pool = InstancePool::<u32, u32>::new(3);
        for k in 1..=3u32 {
            pool.reserve(tag(k)).unwrap().fill(k, k * 10);
        }
        // Use 1 and 3 again: 2 was not used since it was filled.
        drop(pool.take(&1, tag(1)).unwrap());
        drop(pool.take(&3, tag(3)).unwrap());
        pool.reserve(tag(4)).unwrap().fill(4, 40);
        assert!(
            pool.take(&2, tag(2)).is_none(),
            "the one not used since went"
        );
        assert!(pool.take(&1, tag(1)).is_some() && pool.take(&3, tag(3)).is_some());
    }

    #[test]
    fn a_key_still_being_recorded_is_not_present() {
        let pool = InstancePool::<u32, u32>::new(2);
        let recording = pool.reserve(tag(8)).unwrap();
        assert!(!pool.contains(tag(8)), "its recording has not ended");
        assert!(pool.take(&8, tag(8)).is_none());
        recording.fill(8, 80);
        assert!(pool.contains(tag(8)));
    }

    #[test]
    fn a_retain_that_panics_leaves_its_slot_free() {
        let pool = InstancePool::<u32, u32>::new(2);
        pool.reserve(tag(1)).unwrap().fill(1, 10);
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            pool.retain(|_| panic!("the closure broke"))
        }));
        assert!(panicked.is_err());
        assert_eq!(*pool.take(&1, tag(1)).expect("still free").get(), 10);
    }

    #[test]
    fn a_second_instance_of_a_key_is_recorded_beside_the_first() {
        let pool = InstancePool::<u32, u32>::new(4);
        pool.reserve(tag(1)).unwrap().fill(1, 10);
        let first = pool.take(&1, tag(1)).unwrap();
        assert!(pool.take(&1, tag(1)).is_none());
        pool.reserve(tag(1)).unwrap().fill(1, 11);
        let mut second = pool.take(&1, tag(1)).expect("the second instance");
        assert_eq!(*second.get(), 11);
        drop((first, second));
        assert_eq!(pool.len(), 2);
    }

    #[test]
    fn a_full_pool_evicts_a_free_instance_and_refuses_when_all_are_in_use() {
        let pool = InstancePool::<u32, u32>::new(2);
        pool.reserve(tag(1)).unwrap().fill(1, 10);
        pool.reserve(tag(2)).unwrap().fill(2, 20);
        let busy = pool.take(&1, tag(1)).unwrap();
        pool.reserve(tag(3)).unwrap().fill(3, 30);
        assert!(pool.take(&2, tag(2)).is_none(), "the free one was evicted");
        let other = pool.take(&3, tag(3)).unwrap();
        assert!(
            pool.reserve(tag(4)).is_none(),
            "every slot is in use: nothing to evict"
        );
        drop((busy, other));
        assert_eq!(pool.len(), 2);
    }

    #[test]
    fn a_reservation_dropped_unfilled_frees_its_slot_and_a_discarded_lease_goes() {
        let pool = InstancePool::<u32, u32>::new(1);
        drop(pool.reserve(tag(1)).unwrap());
        assert_eq!(pool.len(), 0);
        pool.reserve(tag(1)).unwrap().fill(1, 10);
        pool.take(&1, tag(1)).unwrap().discard();
        assert_eq!(pool.len(), 0);
        assert!(!pool.contains(tag(1)));
    }

    #[test]
    fn retain_drops_the_free_instances_it_refuses_and_leaves_those_in_use() {
        let pool = InstancePool::<u32, u32>::new(4);
        for k in 1..=3u32 {
            pool.reserve(tag(k)).unwrap().fill(k, k * 10);
        }
        let in_use = pool.take(&2, tag(2)).unwrap();
        assert_eq!(
            pool.retain(|k| *k == 1),
            2 - 1,
            "key 3 goes; key 2 is in use"
        );
        assert!(pool.contains(tag(1)) && pool.contains(tag(2)) && !pool.contains(tag(3)));
        drop(in_use);
        assert_eq!(pool.retain(|k| *k == 1), 1);
        assert_eq!(pool.len(), 1);
    }

    struct Counted(Arc<AtomicUsize>);

    impl Drop for Counted {
        fn drop(&mut self) {
            self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
    }

    #[test]
    fn what_a_pool_drops_is_dropped_once() {
        let drops = Arc::new(AtomicUsize::new(0));
        {
            let pool = InstancePool::<u32, Counted>::new(2);
            pool.reserve(tag(1))
                .unwrap()
                .fill(1, Counted(drops.clone()));
            pool.reserve(tag(2))
                .unwrap()
                .fill(2, Counted(drops.clone()));
            pool.reserve(tag(3))
                .unwrap()
                .fill(3, Counted(drops.clone()));
            assert_eq!(
                drops.load(std::sync::atomic::Ordering::SeqCst),
                1,
                "evicted"
            );
            pool.take(&3, tag(3)).unwrap().discard();
            assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 2);
        }
        assert_eq!(
            drops.load(std::sync::atomic::Ordering::SeqCst),
            3,
            "the pool's drop"
        );
    }

    /// Threads run the same keys at once: no instance is ever used by two threads, none waits, and every use finds or
    /// makes an instance.
    #[test]
    fn many_threads_never_share_an_instance_and_never_wait() {
        let pool = InstancePool::<u32, AtomicUsize>::new(64);
        let made = AtomicUsize::new(0);
        let (threads, rounds) = if cfg!(miri) { (3, 6) } else { (8, 2_000) };
        std::thread::scope(|scope| {
            for t in 0..threads {
                let (pool, made) = (&pool, &made);
                scope.spawn(move || {
                    for r in 0..rounds {
                        let key = ((t + r) % 3) as u32;
                        if let Some(mut lease) = pool.take(&key, tag(key)) {
                            // Exclusive use: the instance counts users, and it must be one.
                            let users = lease
                                .get()
                                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                            assert_eq!(users, 0, "two threads in one instance");
                            lease
                                .get()
                                .fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
                        } else if let Some(slot) = pool.reserve(tag(key)) {
                            made.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            slot.fill(key, AtomicUsize::new(0));
                        }
                    }
                });
            }
        });
        assert!(pool.len() >= 3 && pool.len() <= 64);
        assert!(made.load(std::sync::atomic::Ordering::Relaxed) >= 3);
    }

    #[test]
    fn set_partition_covers_every_slot_once_for_edge_capacities() {
        for cap in [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 32, 64, 128, 512] {
            let pool = InstancePool::<u32, u32>::new(cap);
            let expected_cap = cap.max(1);
            assert_eq!(pool.capacity(), expected_cap);
            if expected_cap <= WAY {
                assert_eq!(pool.set_count, 1, "capacity {cap} uses one exact-LRU set");
            }
            let mut next_start = 0;
            for set in 0..pool.set_count {
                let range = pool.range_of_set(set);
                assert_eq!(range.start, next_start, "cap {cap}, set {set}");
                assert!(
                    !range.is_empty() && range.len() <= WAY,
                    "cap {cap}, set {set}: len {} out of 1..={WAY}",
                    range.len()
                );
                next_start = range.end;
            }
            assert_eq!(next_start, expected_cap);
        }
    }

    #[test]
    fn take_reserve_and_contains_probe_at_most_way_slots_regardless_of_capacity() {
        for cap in [512usize, 100] {
            let pool = InstancePool::<u32, u32>::new(cap);
            let target_set = 0;
            let target_range = pool.range_of_set(target_set);
            let set_len = target_range.len();
            assert!(set_len <= WAY);

            // Deterministically find `set_len + 2` distinct keys landing in `target_set`, plus one key in another set.
            let mut same_set = Vec::with_capacity(set_len + 2);
            let mut other_set_key = None;
            let mut candidate = 1u32;
            while same_set.len() < set_len + 2 || other_set_key.is_none() {
                let s = pool.set_index(tag(candidate));
                if s == target_set && same_set.len() < set_len + 2 {
                    same_set.push(candidate);
                } else if s != target_set && other_set_key.is_none() {
                    other_set_key = Some(candidate);
                }
                candidate += 1;
            }
            let other_key = other_set_key.expect("multiple sets exist for cap > WAY");

            // Populate an entry in another set to prove eviction in `target_set` leaves other sets untouched.
            pool.reserve(tag(other_key))
                .unwrap()
                .fill(other_key, other_key * 10);
            assert_eq!(pool.len(), 1);

            // Fill `target_set` completely: every reserve probes <= WAY slots inside `target_range`.
            for &k in &same_set[..set_len] {
                let mut probes = 0usize;
                let res = pool
                    .reserve_with_hook(tag(k), |idx| {
                        assert!(target_range.contains(&idx));
                        probes += 1;
                    })
                    .unwrap();
                assert!(probes <= WAY, "empty reserve probed {probes} > {WAY}");
                res.fill(k, k * 10);
            }
            assert_eq!(pool.len(), 1 + set_len);

            // Miss on `take` and `contains` probes <= WAY slots (not `cap`).
            let miss_key = same_set[set_len];
            let mut take_miss_probes = 0usize;
            assert!(
                pool.take_with_hook(&miss_key, tag(miss_key), |idx| {
                    assert!(target_range.contains(&idx));
                    take_miss_probes += 1;
                })
                .is_none()
            );
            assert_eq!(take_miss_probes, set_len);

            let mut contains_miss_probes = 0usize;
            assert!(!pool.contains_with_hook(tag(miss_key), |idx| {
                assert!(target_range.contains(&idx));
                contains_miss_probes += 1;
            }));
            assert_eq!(contains_miss_probes, set_len);

            // Touch every key in `target_set` except `same_set[1]`, then insert `miss_key` -> evicts `same_set[1]`.
            let victim = same_set[1];
            for &k in &same_set[..set_len] {
                if k == victim {
                    continue;
                }
                let mut hit_probes = 0usize;
                let lease = pool
                    .take_with_hook(&k, tag(k), |idx| {
                        assert!(target_range.contains(&idx));
                        hit_probes += 1;
                    })
                    .expect("key present");
                assert!(hit_probes <= WAY);
                drop(lease);
            }

            let mut evict_probes = 0usize;
            let res = pool
                .reserve_with_hook(tag(miss_key), |idx| {
                    assert!(target_range.contains(&idx));
                    evict_probes += 1;
                })
                .unwrap();
            assert!(
                evict_probes <= WAY,
                "eviction probed {evict_probes} > {WAY}"
            );
            res.fill(miss_key, miss_key * 10);
            assert_eq!(
                pool.len(),
                1 + set_len,
                "eviction keeps live count unchanged"
            );
            assert!(!pool.contains(tag(victim)), "LRU victim in home set went");
            assert!(pool.contains(tag(miss_key)));
            assert!(
                pool.contains(tag(other_key)),
                "eviction in target_set must not disturb other sets"
            );

            // Hold all slots in `target_set` busy: reserve probes <= WAY and returns None.
            let mut held = Vec::with_capacity(set_len);
            for &k in &same_set[..set_len] {
                if k == victim {
                    continue;
                }
                held.push(pool.take(&k, tag(k)).unwrap());
            }
            held.push(pool.take(&miss_key, tag(miss_key)).unwrap());
            let extra = same_set[set_len + 1];
            let mut busy_probes = 0usize;
            assert!(
                pool.reserve_with_hook(tag(extra), |idx| {
                    assert!(target_range.contains(&idx));
                    busy_probes += 1;
                })
                .is_none()
            );
            assert_eq!(busy_probes, set_len);
            drop(held);

            // Verify `len()` stays exact through unfilled reservation drop, discard, and retain.
            pool.take(&miss_key, tag(miss_key)).unwrap().discard();
            assert_eq!(pool.len(), set_len);
            let unfilled = pool.reserve(tag(extra)).unwrap();
            assert_eq!(pool.len(), 1 + set_len);
            drop(unfilled);
            assert_eq!(pool.len(), set_len);
            let dropped = pool.retain(|&k| k == other_key);
            assert_eq!(dropped, set_len - 1);
            assert_eq!(pool.len(), 1);
        }
    }

    struct PanicOnDrop {
        panic: bool,
    }

    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            if self.panic {
                panic!("evicted value drop failed");
            }
        }
    }

    #[test]
    fn a_panicking_eviction_drop_returns_the_slot_empty_and_keeps_len_exact() {
        let pool = InstancePool::<u32, PanicOnDrop>::new(1);
        pool.reserve(tag(1))
            .unwrap()
            .fill(1, PanicOnDrop { panic: true });
        assert_eq!(pool.len(), 1);

        let panicked = catch_unwind(AssertUnwindSafe(|| {
            let _ = pool.reserve(tag(2));
        }));
        assert!(panicked.is_err());

        assert_eq!(pool.len(), 0);
        assert!(!pool.contains(tag(1)));
        assert!(!pool.contains(tag(2)));

        let res = pool
            .reserve(tag(2))
            .expect("slot must be empty and reusable after eviction drop unwind");
        res.fill(2, PanicOnDrop { panic: false });
        assert_eq!(pool.len(), 1);
        assert!(pool.contains(tag(2)));
    }

    #[test]
    fn evicting_a_free_slot_and_dropping_the_reservation_unfilled_decrements_len_and_reuses_the_slot()
     {
        let pool = InstancePool::<u32, u32>::new(2);
        pool.reserve(tag(1)).unwrap().fill(1, 10);
        pool.reserve(tag(2)).unwrap().fill(2, 20);
        // Touch key 2 so key 1 is the LRU victim.
        drop(pool.take(&2, tag(2)).unwrap());
        assert_eq!(pool.len(), 2);

        // Full pool: reserve evicts FREE slot (key 1) -> RECORDING, keeping `live` unchanged.
        let unfilled = pool.reserve(tag(3)).expect("evicts LRU FREE slot");
        assert_eq!(pool.len(), 2, "FREE -> RECORDING keeps live unchanged");
        assert!(!pool.contains(tag(1)), "evicted key is gone");
        assert!(!pool.contains(tag(3)), "unfilled recording is not present");

        // Dropping unfilled transitions RECORDING -> EMPTY and decrements `live`.
        drop(unfilled);
        assert_eq!(pool.len(), 1, "RECORDING -> EMPTY decrements live");
        assert!(pool.contains(tag(2)), "non-evicted key remains");
        assert!(!pool.contains(tag(3)));

        // The EMPTY slot is reused without evicting key 2.
        pool.reserve(tag(4)).unwrap().fill(4, 40);
        assert_eq!(pool.len(), 2);
        assert!(pool.contains(tag(2)), "key 2 was not evicted");
        assert!(pool.contains(tag(4)));
    }
}

/// The pool's handshake under every interleaving the memory model allows.
#[cfg(all(loom, test))]
mod loom_tests {
    use super::*;
    use loom::sync::Arc;
    use loom::sync::atomic::AtomicUsize;
    use loom::thread;

    // Two threads take the one instance of a key: at most one gets it.
    #[test]
    fn loom_one_instance_is_taken_by_one_thread() {
        loom::model(|| {
            let pool = Arc::new(InstancePool::<u32, u32>::new(2));
            pool.reserve(5).unwrap().fill(5, 0);
            let taken = Arc::new(AtomicUsize::new(0));
            let worker = {
                let (pool, taken) = (pool.clone(), taken.clone());
                thread::spawn(move || {
                    if let Some(mut lease) = pool.take(&5, 5) {
                        taken.fetch_add(1, loom::sync::atomic::Ordering::SeqCst);
                        *lease.get() += 1;
                    }
                })
            };
            if let Some(mut lease) = pool.take(&5, 5) {
                taken.fetch_add(1, loom::sync::atomic::Ordering::SeqCst);
                *lease.get() += 1;
            }
            worker.join().unwrap();
            // Whoever took it gave it back: it is takeable again, and the count shows its users in turn.
            let mut again = pool.take(&5, 5).expect("the instance is back");
            assert_eq!(
                *again.get() as usize,
                taken.load(loom::sync::atomic::Ordering::SeqCst)
            );
        });
    }

    // The instance is used by one thread and given back (the lease drops): the next taker, whichever thread it is, sees
    // what the first user wrote, and never sees the instance before.
    #[test]
    fn loom_a_given_back_instance_hands_over_its_contents() {
        loom::model(|| {
            let pool = Arc::new(InstancePool::<u32, u32>::new(2));
            pool.reserve(7).unwrap().fill(7, 0);
            let user = {
                let pool = pool.clone();
                thread::spawn(move || {
                    let Some(mut lease) = pool.take(&7, 7) else {
                        return;
                    };
                    *lease.get() = 42;
                })
            };
            // Either the instance is in use, or it is back with the first user's write.
            if let Some(mut again) = pool.take(&7, 7) {
                let seen = *again.get();
                assert!(seen == 0 || seen == 42);
            }
            user.join().unwrap();
            assert!(matches!(
                *pool.take(&7, 7).expect("given back").get(),
                0 | 42
            ));
        });
    }

    // A thread that finds the key's instance taken reserves a slot of its own and fills it: the two instances are
    // different slots, and the table never loses one.
    #[test]
    fn loom_a_thread_that_finds_the_instance_in_use_records_another() {
        loom::model(|| {
            let pool = Arc::new(InstancePool::<u32, u32>::new(2));
            pool.reserve(9).unwrap().fill(9, 1);
            let worker = {
                let pool = pool.clone();
                thread::spawn(move || {
                    if pool.take(&9, 9).is_none()
                        && let Some(slot) = pool.reserve(9)
                    {
                        slot.fill(9, 2);
                    }
                })
            };
            let mine = pool.take(&9, 9);
            drop(mine);
            worker.join().unwrap();
            assert!(pool.len() >= 1 && pool.len() <= 2);
            assert!(
                pool.take(&9, 9).is_some(),
                "an instance of the key is there"
            );
        });
    }

    // Concurrent take+discard and reserve (evicting FREE or claiming EMPTY) + fill keep `live` exact and never exceed
    // capacity or underflow.
    #[test]
    fn loom_eviction_and_discard_keep_live_exact() {
        loom::model(|| {
            let pool = Arc::new(InstancePool::<u32, u32>::new(1));
            pool.reserve(1).unwrap().fill(1, 10);
            let worker = {
                let pool = pool.clone();
                thread::spawn(move || {
                    if let Some(lease) = pool.take(&1, 1) {
                        lease.discard();
                    }
                    assert!(pool.len() <= 1);
                })
            };
            let filled = if let Some(res) = pool.reserve(2) {
                res.fill(2, 20);
                true
            } else {
                false
            };
            worker.join().unwrap();
            assert_eq!(pool.len(), usize::from(filled));
            assert!(!pool.contains(1));
            assert_eq!(pool.contains(2), filled);
            if filled {
                pool.take(&2, 2).expect("filled key is free").discard();
                assert_eq!(pool.len(), 0);
            } else {
                pool.reserve(3)
                    .expect("discarded slot is reusable")
                    .fill(3, 30);
                assert_eq!(pool.len(), 1);
            }
        });
    }

    // Evicting a FREE slot and dropping the Reservation unfilled (`FREE -> RECORDING -> EMPTY`) racing with another
    // thread's reserve+fill keeps `live` within `0..=capacity` and exact after join.
    #[test]
    fn loom_unfilled_eviction_drop_and_reclaim_keep_live_exact() {
        loom::model(|| {
            let pool = Arc::new(InstancePool::<u32, u32>::new(1));
            pool.reserve(1).unwrap().fill(1, 10);
            let worker = {
                let pool = pool.clone();
                thread::spawn(move || {
                    let res = pool.reserve(2);
                    let reserved = res.is_some();
                    drop(res);
                    assert!(pool.len() <= 1);
                    reserved
                })
            };
            let filled = if let Some(res) = pool.reserve(3) {
                res.fill(3, 30);
                true
            } else {
                false
            };
            let worker_reserved = worker.join().unwrap();
            assert!(filled || worker_reserved);
            assert!(!pool.contains(1));
            let has_3 = pool.contains(3);
            assert_eq!(pool.len(), usize::from(has_3));
            if !filled {
                assert!(!has_3);
                assert!(worker_reserved);
            }
            if !worker_reserved {
                assert!(has_3);
                assert!(filled);
            }
            if has_3 {
                pool.take(&3, 3).expect("key 3 is free").discard();
                assert_eq!(pool.len(), 0);
            } else {
                pool.reserve(4).expect("empty slot is reusable").fill(4, 40);
                assert_eq!(pool.len(), 1);
            }
        });
    }
}
