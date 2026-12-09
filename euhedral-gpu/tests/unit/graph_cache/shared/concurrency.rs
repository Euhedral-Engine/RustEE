use std::sync::Barrier;
use std::thread;

use crate::fake::{FakeGpu, FakeKernel, FakeModule, FakeOp};
use crate::{Enqueue, GpuError, GraphHold, Lane, Module, StreamOptions};

use euhedral_data_structures::sync::ClaimCell;

use super::super::key_state::KeyStates;
use super::test_support::{AbortOnDrop, Adds, KEY, RoundGate, body, rig, word};
use super::*;

/// Threads counting one key at the same instant lose no update, and each count up to the bound is handed out once.
#[test]
fn threads_failing_one_key_together_lose_no_update() {
    const THREADS: usize = 3;
    let rounds = if cfg!(miri) { 5 } else { 2_000 };
    let tables: Vec<ClaimCell<KeyStates<(u16, u32, u64)>>> = (0..rounds)
        .map(|_| ClaimCell::new(KeyStates::new(4, DEFAULT_FAILED_AGE_OUT_USES)))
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
                        out.push(claim_blocking(table).record_failure(KEY, 1).count);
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

/// Concurrent threads hitting one expired unrecordable key age it out and count the age-out exactly once.
#[test]
fn concurrent_age_out_of_one_unrecordable_key_counts_once() {
    const THREADS: usize = 4;
    const AGE_OUT: u64 = 4;
    let rounds = if cfg!(miri) { 5 } else { 2_000 };
    let tables: Vec<ClaimCell<KeyStates<(u16, u32, u64)>>> = (0..rounds)
        .map(|_| {
            let mut s = KeyStates::new(4, AGE_OUT);
            assert!(s.mark_unrecordable(KEY, 1).newly_unrecordable);
            ClaimCell::new(s)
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
                        let see = claim_blocking(table).see(KEY, 1 + AGE_OUT);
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
        .rposition(|op| matches!(op, FakeOp::Await { lane: 1, .. }))
        .expect("lane b waited");
    let launch = log
        .iter()
        .rposition(|op| matches!(op, FakeOp::Launch { lane: 1, .. }))
        .expect("the replay's launch");
    assert!(wait < launch, "{log:?}");
}
