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
fn evicting_a_free_slot_and_dropping_the_reservation_unfilled_decrements_len_and_reuses_the_slot() {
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
