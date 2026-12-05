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
