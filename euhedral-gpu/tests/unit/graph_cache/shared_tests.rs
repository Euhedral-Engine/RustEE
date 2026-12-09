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
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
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
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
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
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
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
    {
        let mut guard = cache.state.acquire();
        let now = guard.uses();
        assert!(
            guard
                .core
                .key_states
                .mark_unrecordable(KEY, now)
                .newly_unrecordable
        );
    }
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

/// A success clears the count of consecutive failures; a key with no entry gets none.
#[test]
fn a_recording_that_succeeds_clears_the_keys_count() {
    let mut states = KeyStates::new(16, DEFAULT_FAILED_AGE_OUT_USES);
    states.note_recorded(KEY);
    assert_eq!(states.record_failure(KEY, 1).count, 1);
    assert_eq!(states.record_failure(KEY, 2).count, 2);
    states.note_recorded(KEY);
    assert_eq!(states.record_failure(KEY, 3).count, 1);
    assert_eq!(states.record_failure(KEY, 4).count, 2);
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
    const THREADS: usize = 3;
    let rounds = if cfg!(miri) { 5 } else { 2_000 };
    let tables: Vec<SpinCell<KeyStates<(u16, u32, u64)>>> = (0..rounds)
        .map(|_| SpinCell::new(KeyStates::new(4, DEFAULT_FAILED_AGE_OUT_USES)))
        .collect();
    let gate = RoundGate::new(THREADS);
    let results: Vec<Vec<u64>> = thread::scope(|scope| {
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
                        out.push(table.acquire().record_failure(KEY, 1).count);
                    }
                    out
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
    let mut states = KeyStates::new(16, DEFAULT_FAILED_AGE_OUT_USES);
    let (a, b) = ((1u16, 1u32, 1u64), (2u16, 2u32, 2u64));
    assert_eq!(states.record_failure(a, 1).count, 1);
    assert_eq!(states.record_failure(b, 1).count, 1);
    assert_eq!(states.record_failure(a, 1).count, 2);
    let third = states.record_failure(a, 1);
    assert_eq!(third.count, 3);
    assert!(third.newly_unrecordable, "reaching the bound marks once");
    let sat = states.record_failure(a, 1);
    assert_eq!(sat.count, 3, "saturates");
    assert!(!sat.newly_unrecordable, "already marked");
    assert_eq!(states.record_failure(b, 1).count, 2);
    assert!(!states.mark_unrecordable(a, 1).newly_unrecordable);
    assert!(states.mark_unrecordable(b, 1).newly_unrecordable);
    assert!(
        !states.mark_unrecordable(b, 1).newly_unrecordable,
        "marked once"
    );
}

/// An unrecordable mark is not forgotten by a crowd of other keys' sightings, and key-state memory stays bounded.
#[test]
fn a_crowd_of_sightings_does_not_forget_an_unrecordable_key() {
    let mut states = KeyStates::new(4, DEFAULT_FAILED_AGE_OUT_USES);
    let bad = (9u16, 9u32, 9u64);
    states.mark_unrecordable(bad, 1);
    let crowd = if cfg!(miri) { 200 } else { 50_000u64 };
    for key in 0..crowd {
        let out = states.see((1u16, 1u32, key), 1);
        assert!(!out.unrecordable);
    }
    assert!(
        states.see(bad, 1).unrecordable,
        "unrecordable key must survive plain sightings churn"
    );
    assert!(
        states.states.len() <= states.seen_limit + states.failed_limit,
        "key-state map must stay bounded: len={} limit={}",
        states.states.len(),
        states.seen_limit + states.failed_limit
    );
    assert!(
        states.seen_order.len() <= states.seen_limit.saturating_mul(2),
        "seen queue must stay bounded"
    );
}

/// Repeated `Seen -> Failed -> Seen` cycles never break FIFO order or grow `seen_order` past `2 * seen_limit`.
#[test]
fn seen_failed_seen_cycles_preserve_fifo_order_and_bound_seen_queue() {
    let mut states = KeyStates::new(2, DEFAULT_FAILED_AGE_OUT_USES); // seen_limit = 8
    let cycling = (1u16, 0u32, 0u64);
    assert!(!states.see(cycling, 1).seen);

    // Cycle `cycling` through Seen -> Failed -> Seen many times.
    for round in 0..40u64 {
        assert_eq!(states.record_failure(cycling, round + 1).count, 1);
        states.note_recorded(cycling);
        assert!(
            states.seen_order.len() <= states.seen_limit.saturating_mul(2),
            "round {round}: seen_order exceeded bound: {}",
            states.seen_order.len()
        );
    }

    // Fill the remaining seen_limit - 1 slots with keys 1..8, then insert key 8 (triggers 1 eviction).
    // `cycling` was re-inserted most recently before 1..8, wait: keys 1..8 came AFTER `cycling` was
    // re-inserted, so `cycling` is now the oldest live Seen entry unless we cycle `cycling` one more
    // time after inserting 1..8. Cycle `cycling` AFTER 1..7 so key 1 is oldest and `cycling` is newest!
    for k in 1..states.seen_limit as u64 {
        assert!(!states.see((1, 0, k), 100).seen);
    }
    assert_eq!(states.record_failure(cycling, 100).count, 1);
    states.note_recorded(cycling);
    // Insert one more new key: key 1 (oldest) must be evicted, NOT `cycling` (newest)!
    assert!(!states.see((1, 0, 999), 100).seen);
    assert!(
        states.see(cycling, 100).seen,
        "re-inserted cycling key must not be prematurely evicted by stale queue entries"
    );
    assert!(
        !states.see((1, 0, 1), 100).seen,
        "true oldest key 1 should have been evicted in FIFO order"
    );
    assert!(states.seen_order.len() <= states.seen_limit.saturating_mul(2));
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
        let ran = thread::scope(|scope| {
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

/// When every cached instance is checked out (pinned), another worker runs directly without waiting or evicting.
#[test]
fn all_pinned_cache_runs_directly_without_waiting_or_evicting() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, u64>::with_capacity(2);
    {
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        assert_eq!(
            cache.warm(&gpu, &lane, 1, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            cache.warm(&gpu, &lane, 2, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
    }

    let entered = RoundGate::new(3);
    let release = RoundGate::new(3);

    struct GatedBody<'a> {
        inner: Adds<'a>,
        entered: &'a RoundGate,
        release: &'a RoundGate,
    }

    impl GraphBody<FakeGpu> for GatedBody<'_> {
        fn enqueue<E: Enqueue<Kernel = FakeKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            assert!(self.entered.wait(0));
            assert!(self.release.wait(0));
            self.inner.enqueue(enq)
        }
    }

    let (ran_a, ran_b, ran_c) = thread::scope(|scope| {
        let _abort_e = AbortOnDrop(&entered);
        let _abort_r = AbortOnDrop(&release);
        let h1 = scope.spawn(|| {
            let _abort_e = AbortOnDrop(&entered);
            let _abort_r = AbortOnDrop(&release);
            let mut hold = GraphHold::new();
            let mut b = GatedBody {
                inner: body(&kernel, at, 1, 1),
                entered: &entered,
                release: &release,
            };
            cache.run(&gpu, &lane, 1, &mut b, &mut hold).unwrap()
        });
        let h2 = scope.spawn(|| {
            let _abort_e = AbortOnDrop(&entered);
            let _abort_r = AbortOnDrop(&release);
            let mut hold = GraphHold::new();
            let mut b = GatedBody {
                inner: body(&kernel, at, 1, 1),
                entered: &entered,
                release: &release,
            };
            cache.run(&gpu, &lane, 2, &mut b, &mut hold).unwrap()
        });
        // Wait until both slots are checked out and pinned inside their update passes.
        assert!(entered.wait(0));
        assert!(cache.contains(&1) && cache.contains(&2));
        let mut hold = GraphHold::new();
        let mut b = body(&kernel, at, 1, 1);
        let third = cache.warm(&gpu, &lane, 3, &mut b, &mut hold).unwrap();
        assert!(release.wait(0));
        (h1.join().unwrap(), h2.join().unwrap(), third)
    });

    assert_eq!(ran_a, Ran::Replayed);
    assert_eq!(ran_b, Ran::Replayed);
    assert_eq!(ran_c, Ran::Direct, "all slots were pinned");
    assert!(cache.contains(&1) && cache.contains(&2) && !cache.contains(&3));
    assert_eq!(cache.len(), 2);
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
    use std::panic::{AssertUnwindSafe, catch_unwind};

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
        SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT).unwrap();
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
        SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT).unwrap();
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
        SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT).unwrap();
    let mut hold = GraphHold::new();
    let mut b = body(&kernel, at, 2, 1);

    // KEY_A: only 2 uses elapse (< AGE_OUT) before shape changes -> still unrecordable, instance discarded.
    cache.warm(&gpu, &lane, KEY_A, &mut b, &mut hold).unwrap();
    {
        let mut guard = cache.state.acquire();
        let now = guard.uses();
        assert!(
            guard
                .core
                .key_states
                .mark_unrecordable(KEY_A, now)
                .newly_unrecordable
        );
    }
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
    {
        let mut guard = cache.state.acquire();
        let now = guard.uses();
        assert!(
            guard
                .core
                .key_states
                .mark_unrecordable(KEY_B, now)
                .newly_unrecordable
        );
    }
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

/// Cleared and aged-out failure entries are reclaimed across many more keys than the table bound.
#[test]
fn cleared_and_aged_out_failed_slots_are_reused_across_more_keys_than_the_table_holds() {
    // Part 1: cleared entries from succeeded recordings are reused across 64 distinct keys with bound 8.
    let mut states = KeyStates::new(2, 100);
    for key in 0..64u64 {
        let k = (1u16, 0u32, key);
        assert_eq!(states.record_failure(k, 1).count, 1);
        assert_eq!(states.record_failure(k, 1).count, 2);
        states.note_recorded(k);
    }

    // Part 2: aged-out unrecordable entries are reclaimed across 40 keys with capacity 2 (bound 8).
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
        // Advance AGE_OUT uses so every unrecordable entry in the batch can be reclaimed by the next batch.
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
        "expired entries beyond the bound must be reclaimed: {stats:?}"
    );

    // Warming every key after aging out succeeds and flushes any remaining expired unrecordable entries.
    for k in 0..TOTAL_KEYS {
        let key = (1u16, 0u32, k);
        assert_eq!(
            cache.warm(&gpu, &lane, key, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.stats().aged_out_unrecordable, TOTAL_KEYS);
}

/// Deadline-bounded round barrier for multi-threaded tests.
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

/// Concurrent threads hitting one expired unrecordable key age it out and count the age-out exactly once.
#[test]
fn concurrent_age_out_of_one_unrecordable_key_counts_once() {
    const THREADS: usize = 4;
    const AGE_OUT: u64 = 4;
    let rounds = if cfg!(miri) { 5 } else { 2_000 };
    let tables: Vec<SpinCell<KeyStates<(u16, u32, u64)>>> = (0..rounds)
        .map(|_| {
            let mut s = KeyStates::new(4, AGE_OUT);
            assert!(s.mark_unrecordable(KEY, 1).newly_unrecordable);
            SpinCell::new(s)
        })
        .collect();
    let gate = RoundGate::new(THREADS);
    let results: Vec<Vec<(bool, u64)>> = thread::scope(|scope| {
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
                        let see = table.acquire().see(KEY, 1 + AGE_OUT);
                        out.push((see.unrecordable, see.aged_out));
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
            let (unrecordable, aged) = thread[round];
            assert!(
                !unrecordable,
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
        SharedGraphCache::<FakeGpu, _>::with_capacity_and_age_out(DEFAULT_GRAPHS, AGE_OUT).unwrap();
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
