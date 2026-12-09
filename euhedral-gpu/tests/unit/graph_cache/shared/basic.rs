use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::fake::{FakeGpu, FakeKernel};
use crate::{Enqueue, GpuError, GraphHold};

use super::test_support::{Adds, KEY, Library, body, rig, word};
use super::*;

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
    assert!(cache.contains(&(1, 0, 0)) && cache.contains(&(1, 0, 2)) && cache.contains(&(1, 0, 3)));
    assert!(!cache.contains(&(1, 0, 1)), "the least recently used went");
}

/// Exact global LRU eviction holds across capacities above 8 regardless of key hashing.
#[test]
fn exact_global_lru_eviction_across_capacities_above_eight() {
    const CAP: usize = 16;
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, u64>::with_capacity(CAP);
    let mut hold = GraphHold::new();
    let mut b = body(&kernel, at, 1, 0);

    for k in 0..CAP as u64 {
        assert_eq!(
            cache.warm(&gpu, &lane, k, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
    }
    // Refresh keys 0..8 so 8..16 are globally the least recently used across the whole cache.
    for k in 0..(CAP / 2) as u64 {
        assert_eq!(
            cache.run(&gpu, &lane, k, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        );
    }
    // Insert 8 new keys: keys 8..16 must be evicted, while 0..8 remain.
    for k in 100..(100 + (CAP / 2) as u64) {
        assert_eq!(
            cache.warm(&gpu, &lane, k, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.len(), CAP);
    for k in 0..(CAP / 2) as u64 {
        assert!(cache.contains(&k), "recently used key {k} must stay");
    }
    for k in (CAP / 2) as u64..CAP as u64 {
        assert!(!cache.contains(&k), "globally oldest key {k} must evict");
    }
    for k in 100..(100 + (CAP / 2) as u64) {
        assert!(cache.contains(&k), "newly warmed key {k} must stay");
    }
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

/// Evicted, retained, and discarded graphs drop strictly outside the CAS guard so a `Drop`
/// implementation that inspects the cache never deadlocks.
#[test]
fn graph_drops_on_eviction_retain_and_discard_happen_outside_the_cas_guard() {
    struct ReenterOnDrop {
        cache: Arc<SharedGraphCache<FakeGpu, u64>>,
        key: u64,
        observed: Arc<AtomicBool>,
    }

    impl Drop for ReenterOnDrop {
        fn drop(&mut self) {
            let _ = self.cache.len();
            let _ = self.cache.contains(&self.key);
            let _ = self.cache.stats();
            self.observed.store(true, Ordering::SeqCst);
        }
    }

    struct KeepingBody<'a> {
        inner: Adds<'a>,
        cache: Arc<SharedGraphCache<FakeGpu, u64>>,
        key: u64,
        observed: Arc<AtomicBool>,
        library: bool,
    }

    impl GraphBody<FakeGpu> for KeepingBody<'_> {
        fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            if self.library {
                let _ = enq.raw_stream();
            }
            self.inner.enqueue(enq)?;
            enq.keep_with(|| ReenterOnDrop {
                cache: self.cache.clone(),
                key: self.key,
                observed: self.observed.clone(),
            });
            Ok(())
        }
    }

    let (gpu, lane, kernel, at) = rig();

    // Case 1: eviction during reserve drops the evicted graph outside the CAS guard.
    {
        let cache = Arc::new(SharedGraphCache::<FakeGpu, u64>::with_capacity(1));
        let observed = Arc::new(AtomicBool::new(false));
        {
            let mut hold = GraphHold::new();
            let mut b = KeepingBody {
                inner: body(&kernel, at, 1, 1),
                cache: cache.clone(),
                key: 1,
                observed: observed.clone(),
                library: false,
            };
            assert_eq!(
                cache.warm(&gpu, &lane, 1, &mut b, &mut hold).unwrap(),
                Ran::Recorded
            );
        }
        assert!(!observed.load(Ordering::SeqCst), "graph still cached");
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        assert_eq!(
            cache.warm(&gpu, &lane, 2, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
        assert!(
            observed.load(Ordering::SeqCst),
            "evicted graph dropped and re-entered cache outside guard"
        );
    }

    // Case 2: retain drops refused graphs outside the CAS guard.
    {
        let cache = Arc::new(SharedGraphCache::<FakeGpu, u64>::with_capacity(4));
        let observed = Arc::new(AtomicBool::new(false));
        {
            let mut hold = GraphHold::new();
            let mut b = KeepingBody {
                inner: body(&kernel, at, 1, 1),
                cache: cache.clone(),
                key: 10,
                observed: observed.clone(),
                library: false,
            };
            assert_eq!(
                cache.warm(&gpu, &lane, 10, &mut b, &mut hold).unwrap(),
                Ran::Recorded
            );
        }
        assert!(!observed.load(Ordering::SeqCst));
        assert_eq!(cache.retain(|_| false), 1);
        assert!(
            observed.load(Ordering::SeqCst),
            "retained-out graph dropped and re-entered cache outside guard"
        );
    }

    // Case 3: discard on library-stream detection drops the discarded graph outside the CAS guard.
    {
        let cache = Arc::new(SharedGraphCache::<FakeGpu, u64>::with_capacity(4));
        let observed = Arc::new(AtomicBool::new(false));
        {
            let mut hold = GraphHold::new();
            let mut b = KeepingBody {
                inner: body(&kernel, at, 1, 1),
                cache: cache.clone(),
                key: 20,
                observed: observed.clone(),
                library: false,
            };
            assert_eq!(
                cache.warm(&gpu, &lane, 20, &mut b, &mut hold).unwrap(),
                Ran::Recorded
            );
        }
        assert!(!observed.load(Ordering::SeqCst));
        let mut hold = GraphHold::new();
        let mut b = Library {
            inner: body(&kernel, at, 1, 1),
            library: true,
        };
        assert_eq!(
            cache.run(&gpu, &lane, 20, &mut b, &mut hold).unwrap(),
            Ran::Direct
        );
        assert!(
            observed.load(Ordering::SeqCst),
            "discarded graph dropped and re-entered cache outside guard"
        );
    }

    // Case 4: discard after MAX_FAILED_RECORDINGS failed re-records drops outside the CAS guard.
    {
        let cache = Arc::new(SharedGraphCache::<FakeGpu, u64>::with_capacity(4));
        let observed = Arc::new(AtomicBool::new(false));
        {
            let mut hold = GraphHold::new();
            let mut b = KeepingBody {
                inner: body(&kernel, at, 1, 1),
                cache: cache.clone(),
                key: 30,
                observed: observed.clone(),
                library: false,
            };
            assert_eq!(
                cache.warm(&gpu, &lane, 30, &mut b, &mut hold).unwrap(),
                Ran::Recorded
            );
        }
        assert!(!observed.load(Ordering::SeqCst));
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 2, 1);
        for _ in 0..MAX_FAILED_RECORDINGS {
            gpu.fail_next_recording();
            assert_eq!(
                cache.run(&gpu, &lane, 30, &mut b, &mut hold).unwrap(),
                Ran::Direct
            );
        }
        assert!(
            observed.load(Ordering::SeqCst),
            "failed-rerecord discarded graph dropped and re-entered cache outside guard"
        );
    }
}

/// `SharedGraphCache::retain` invokes `keep` outside the CAS guard so re-entrant cache queries
/// never deadlock and a panicking `keep` leaves the cache unlocked and consistent.
#[test]
fn shared_retain_runs_predicate_outside_guard_and_survives_panic() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, u64>::with_capacity(8);
    let mut hold = GraphHold::new();
    let mut b = body(&kernel, at, 1, 1);
    for k in 0..6u64 {
        assert_eq!(
            cache.warm(&gpu, &lane, k, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
    }

    // Re-entrant predicate querying len, contains, and stats must not deadlock.
    let inspected = AtomicUsize::new(0);
    let dropped = cache.retain(|&k| {
        assert_eq!(cache.len(), 6);
        assert!(cache.contains(&k));
        let _ = cache.stats();
        inspected.fetch_add(1, Ordering::Relaxed);
        k % 2 == 0
    });
    assert_eq!(inspected.load(Ordering::Relaxed), 6);
    assert_eq!(dropped, 3);
    assert_eq!(cache.len(), 3);
    for k in [0, 2, 4] {
        assert!(cache.contains(&k));
    }
    for k in [1, 3, 5] {
        assert!(!cache.contains(&k));
    }

    // Panicking predicate must leave the guard released and remaining entries intact.
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        cache.retain(|&k| {
            assert!(k != 2, "predicate panic");
            false
        });
    }));
    assert!(panicked.is_err());
    assert_eq!(cache.len(), 3);
    for k in [0, 2, 4] {
        assert!(cache.contains(&k));
        assert_eq!(
            cache.run(&gpu, &lane, k, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        );
    }
}
