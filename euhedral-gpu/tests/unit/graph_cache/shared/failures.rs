use crate::fake::{FakeGpu, FakeKernel};
use crate::{Enqueue, GpuError, GraphHold};

use super::test_support::{Adds, KEY, Library, body, rig, word};
use super::*;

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

/// Aged-out unrecordable entries are reclaimed across many more keys than the table bound.
#[test]
fn aged_out_unrecordable_entries_are_reclaimed_across_more_keys_than_the_bound() {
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

    for k in 0..TOTAL_KEYS {
        let key = (1u16, 0u32, k);
        assert_eq!(
            cache.warm(&gpu, &lane, key, &mut b, &mut hold).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.stats().aged_out_unrecordable, TOTAL_KEYS);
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
