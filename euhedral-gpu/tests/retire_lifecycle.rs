//! Public-API lifecycle tests for the direct callback-fed `RetirePool` (`LatticeSource`),
//! `RetirePoolSpec`, `RetireNotify`, and `SlotNotify`.

#![cfg(feature = "fake")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures record delivered frames behind a mutex and drive scoped concurrency tests"
)]

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
#[cfg(not(miri))]
use std::time::{Duration, Instant};

use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{AbstractExecutor as _, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::queues::queue_utils::MAX_SIZE;
use euhedral_gpu::fake::{FakeGpu, FakeStream};
use euhedral_gpu::{
    Continuation, Gpu, GpuError, POISONED_STATUS, RetireNotify, RetirePool, RetirePoolSpec,
    RetireTicket, SlotNotify, Stream, StreamOptions, retire_into, retire_into_with,
};
use euhedral_graph::{LanePool, RetireSlot};

type SeenEntry = (RetireTicket, Option<GpuError>);
type SeenList = Arc<Mutex<Vec<SeenEntry>>>;
type IdSet = Arc<Mutex<HashSet<usize>>>;

#[cfg(not(miri))]
const HANG_GUARD: Duration = Duration::from_secs(10);

fn wait_until(what: &str, mut cond: impl FnMut() -> bool) {
    #[cfg(not(miri))]
    let deadline = Instant::now() + HANG_GUARD;
    while !cond() {
        #[cfg(not(miri))]
        assert!(Instant::now() < deadline, "timed out waiting for: {what}");
        #[cfg(miri)]
        let _ = what;
        std::thread::yield_now();
    }
}

struct StopOnDrop<'a>(&'a AtomicBool);
impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

mod common;
#[path = "common/inbox.rs"]
mod inbox;

use common::Runner;
use inbox::sink_with_inbox;

fn open_pool(
    names: &[&str],
) -> (
    Arc<FakeGpu>,
    Arc<LanePool>,
    Vec<FakeStream>,
    Arc<RetirePool<FakeStream>>,
) {
    let gpu = FakeGpu::new();
    let (lanes, streams) = gpu.open_lanes(names, StreamOptions::default()).unwrap();
    let pool = RetirePool::<FakeStream>::new(lanes.clone());
    (gpu, lanes, streams, pool)
}

#[test]
fn on_complete_fires_once_after_forced_complete_via_inherent_and_trait_object() {
    let (gpu, _lanes, mut streams, pool) = open_pool(&["a"]);
    let (dl_queue, dl_inbox) = sink_with_inbox();
    let dl_reasons = Arc::new(Mutex::new(Vec::new()));
    let dl_handle = DeadLetterHandle::new(dl_queue.clone(), {
        let dl_reasons = dl_reasons.clone();
        move |frame, reason| {
            dl_reasons.lock().unwrap().push(reason);
            drop(frame);
        }
    });

    retire_into(streams.remove(0), &pool, Some(&dl_handle), |_, _, _| {}).unwrap();
    assert_eq!(pool.in_flight(), 1);

    let fired = Arc::new(AtomicUsize::new(0));
    let saw_complete_and_released = Arc::new(AtomicBool::new(false));
    {
        let fired = fired.clone();
        let saw = saw_complete_and_released.clone();
        let pool_check = pool.clone();
        let dl_check = dl_queue.clone();
        assert!(
            pool.on_complete(Box::new(move || {
                fired.fetch_add(1, Ordering::SeqCst);
                // Synchronous abandonment must already have completed before `on_complete` fires.
                if pool_check.is_complete() && pool_check.in_flight() == 0 && dl_check.size() == 1 {
                    saw.store(true, Ordering::SeqCst);
                }
            }))
            .is_ok()
        );
    }

    // Duplicate registration is refused untouched via both inherent method and `dyn LatticeSource`.
    let dup_ran = Arc::new(AtomicBool::new(false));
    let source: &dyn LatticeSource = &*pool;
    let dup_clone = dup_ran.clone();
    let rejected = source.on_complete(Box::new(move || {
        dup_clone.store(true, Ordering::SeqCst);
    }));
    assert!(rejected.is_err());
    assert!(!dup_ran.load(Ordering::SeqCst));

    pool.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert!(saw_complete_and_released.load(Ordering::SeqCst));

    // Forced complete is idempotent.
    pool.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // Late registration after completion runs immediately on the caller thread.
    let late_ran = Arc::new(AtomicBool::new(false));
    let late_clone = late_ran.clone();
    assert!(
        source
            .on_complete(Box::new(move || {
                late_clone.store(true, Ordering::SeqCst);
            }))
            .is_ok()
    );
    assert!(late_ran.load(Ordering::SeqCst));

    gpu.run_until_idle();
    inbox::work(&dl_queue, &dl_inbox);
    assert_eq!(
        *dl_reasons.lock().unwrap(),
        [DeadLetterReason::SourceCompleted]
    );
}

#[test]
fn on_complete_panic_is_contained_without_unwinding() {
    let (_gpu, _lanes, _streams, pool) = open_pool(&["a"]);
    assert!(
        pool.on_complete(Box::new(|| {
            panic!("deliberate test panic inside on_complete");
        }))
        .is_ok()
    );
    pool.complete();
    assert!(pool.is_complete());
}

#[test]
fn complete_gracefully_empty_pool_completes_and_fires_immediately() {
    let (_gpu, _lanes, _streams, pool) = open_pool(&["a"]);
    let fired = Arc::new(AtomicUsize::new(0));
    let fired_clone = fired.clone();
    assert!(
        pool.on_complete(Box::new(move || {
            fired_clone.fetch_add(1, Ordering::SeqCst);
        }))
        .is_ok()
    );
    assert!(!pool.is_closing());
    assert!(!pool.is_complete());

    pool.complete_gracefully();
    assert!(pool.is_closing());
    assert!(pool.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // Idempotent second call.
    pool.complete_gracefully();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

#[test]
fn complete_gracefully_refuses_new_retirements_and_drains_via_pull() {
    let gpu = FakeGpu::new();
    let (lanes, mut streams) = gpu
        .open_lanes(&["a", "b", "c"], StreamOptions::default())
        .unwrap();
    let pool = RetirePool::<FakeStream, u32>::new(lanes.clone());
    let ran = Arc::new(Mutex::new(Vec::new()));

    for idx in 0..2u32 {
        let ran = ran.clone();
        retire_into_with(
            streams.remove(0),
            idx + 10,
            &pool,
            None,
            move |mut s, state, ticket, _| {
                assert_eq!(s.confirm_retired(ticket), None);
                ran.lock().unwrap().push((state, ticket.seq()));
            },
        )
        .unwrap();
    }
    assert_eq!(pool.in_flight(), 2);

    let fired = Arc::new(AtomicUsize::new(0));
    let fired_clone = fired.clone();
    assert!(
        pool.on_complete(Box::new(move || {
            fired_clone.fetch_add(1, Ordering::SeqCst);
        }))
        .is_ok()
    );

    pool.complete_gracefully();
    assert!(pool.is_closing());
    assert!(!pool.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 0);

    // New retirement is refused untouched while gracefully closing.
    let err = retire_into_with(streams.remove(0), 99u32, &pool, None, |_, _, _, _| {})
        .expect_err("gracefully closing pool must refuse new retirements");
    assert!(matches!(err.error, GpuError::Invalid(_)));
    assert_eq!(err.state, 99);
    // Nothing was armed on the refused stream: a fresh pool still gets seq 0.
    let fresh = RetirePool::<FakeStream>::new(lanes.clone());
    let fresh_seq = Arc::new(Mutex::new(None));
    let fresh_seq_clone = fresh_seq.clone();
    retire_into(err.stream, &fresh, None, move |_, ticket, _| {
        *fresh_seq_clone.lock().unwrap() = Some(ticket.seq());
    })
    .unwrap();

    gpu.run_until_idle();

    // Pull 1st frame: still 1 in flight, so `on_complete` must NOT have fired yet.
    let mut pulled_one = Vec::new();
    let count = pool.pull(&mut |f| pulled_one.push(f), &mut |_| false, 1);
    assert_eq!(count, 1);
    assert_eq!(pool.in_flight(), 1);
    assert!(!pool.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    for frame in pulled_one {
        DefaultExecutor::new().run(frame);
    }

    // Pull 2nd (final) frame: `on_complete` fires once the final frame drains.
    let mut pulled_two = Vec::new();
    let count = pool.pull(&mut |f| pulled_two.push(f), &mut |_| false, 10);
    assert_eq!(count, 1);
    assert_eq!(pool.in_flight(), 0);
    assert!(pool.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    for frame in pulled_two {
        DefaultExecutor::new().run(frame);
    }

    let ran = ran.lock().unwrap();
    assert_eq!(*ran, [(10, 0), (11, 0)]);

    // Verify the refused stream's fresh arm ran with seq 0.
    let mut fresh_frames = Vec::new();
    assert_eq!(
        fresh.pull(&mut |f| fresh_frames.push(f), &mut |_| false, 4),
        1
    );
    for frame in fresh_frames {
        DefaultExecutor::new().run(frame);
    }
    assert_eq!(*fresh_seq.lock().unwrap(), Some(0));
}

#[test]
fn complete_gracefully_drains_via_request_and_fires_after_final_frame() {
    let (gpu, _lanes, mut streams, pool) = open_pool(&["a", "b"]);
    pool.clone().add_downstream(Arc::new(Runner));

    let ran = Arc::new(AtomicUsize::new(0));
    let fired = Arc::new(AtomicUsize::new(0));
    let ran_at_fire = Arc::new(AtomicUsize::new(0));
    {
        let fired = fired.clone();
        let ran = ran.clone();
        let ran_at_fire = ran_at_fire.clone();
        assert!(
            pool.on_complete(Box::new(move || {
                fired.fetch_add(1, Ordering::SeqCst);
                ran_at_fire.store(ran.load(Ordering::SeqCst), Ordering::SeqCst);
            }))
            .is_ok()
        );
    }

    for _ in 0..2 {
        let ran = ran.clone();
        retire_into(streams.remove(0), &pool, None, move |mut s, ticket, _| {
            assert_eq!(s.confirm_retired(ticket), None);
            ran.fetch_add(1, Ordering::SeqCst);
        })
        .unwrap();
    }

    pool.complete_gracefully();
    gpu.run_until_idle();

    // Request 1 frame at a time: only after the 2nd frame completes should `on_complete` fire.
    pool.request(1);
    assert_eq!(ran.load(Ordering::SeqCst), 1);
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    assert!(!pool.is_complete());

    pool.request(1);
    assert_eq!(ran.load(Ordering::SeqCst), 2);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    assert_eq!(ran_at_fire.load(Ordering::SeqCst), 2);
    assert!(pool.is_complete());
}

#[test]
fn forced_complete_escalates_graceful_close_and_fires_on_complete_once() {
    let (gpu, _lanes, mut streams, pool) = open_pool(&["a", "b"]);
    let (dl_queue, dl_inbox) = sink_with_inbox();
    let dl_count = Arc::new(AtomicUsize::new(0));
    let dl_handle = DeadLetterHandle::new(dl_queue.clone(), {
        let dl_count = dl_count.clone();
        move |frame, _| {
            dl_count.fetch_add(1, Ordering::SeqCst);
            drop(frame);
        }
    });

    let ran = Arc::new(AtomicUsize::new(0));
    for _ in 0..2 {
        let ran = ran.clone();
        retire_into(
            streams.remove(0),
            &pool,
            Some(&dl_handle),
            move |_, _, _| {
                ran.fetch_add(1, Ordering::SeqCst);
            },
        )
        .unwrap();
    }

    let fired = Arc::new(AtomicUsize::new(0));
    let fired_clone = fired.clone();
    assert!(
        pool.on_complete(Box::new(move || {
            fired_clone.fetch_add(1, Ordering::SeqCst);
        }))
        .is_ok()
    );

    pool.complete_gracefully();
    gpu.run_until_idle();

    // Drain 1 of the 2 ready frames.
    let mut pulled = Vec::new();
    assert_eq!(pool.pull(&mut |f| pulled.push(f), &mut |_| false, 1), 1);
    for frame in pulled {
        DefaultExecutor::new().run(frame);
    }
    assert_eq!(ran.load(Ordering::SeqCst), 1);
    assert_eq!(fired.load(Ordering::SeqCst), 0);

    // Escalate with forced `complete()`: abandons the remaining frame and fires `on_complete` once.
    pool.complete();
    assert!(pool.is_complete());
    assert_eq!(pool.in_flight(), 0);
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    inbox::work(&dl_queue, &dl_inbox);
    assert_eq!(dl_count.load(Ordering::SeqCst), 1);
}

#[test]
fn pull_stop_predicate_leaves_stopped_frame_at_head_for_next_pull_and_request() {
    let (gpu, _lanes, mut streams, pool) = open_pool(&["a", "b", "c"]);
    let order = Arc::new(Mutex::new(Vec::new()));

    for id in 0..3usize {
        let order = order.clone();
        retire_into(streams.remove(0), &pool, None, move |_, _, _| {
            order.lock().unwrap().push(id);
        })
        .unwrap();
    }
    gpu.run_until_idle();

    // Stop before the 2nd frame: only frame 0 is pulled; frame 1 remains at the head.
    let mut seen_in_stop = 0usize;
    let mut batch1: Vec<FrameBox> = Vec::new();
    let pulled = pool.pull(
        &mut |f| batch1.push(f),
        &mut |_| {
            seen_in_stop += 1;
            seen_in_stop == 2
        },
        10,
    );
    assert_eq!(pulled, 1);
    assert_eq!(pool.in_flight(), 2);

    // Stopping immediately on the head frame returns 0 and preserves frame 1.
    let mut batch_empty: Vec<FrameBox> = Vec::new();
    let pulled = pool.pull(&mut |f| batch_empty.push(f), &mut |_| true, 10);
    assert_eq!(pulled, 0);
    assert!(batch_empty.is_empty());
    assert_eq!(pool.in_flight(), 2);

    // Next pull delivers frame 1, leaving frame 2.
    let mut batch2: Vec<FrameBox> = Vec::new();
    let pulled = pool.pull(&mut |f| batch2.push(f), &mut |_| false, 1);
    assert_eq!(pulled, 1);
    assert_eq!(pool.in_flight(), 1);

    // Request delivers frame 2 through downstream.
    let inbox = inbox::retire_inbox(&pool);
    pool.request(10);
    assert_eq!(pool.in_flight(), 0);

    for f in batch1.into_iter().chain(batch2) {
        DefaultExecutor::new().run(f);
    }
    inbox::run_delivered(&inbox);
    assert_eq!(*order.lock().unwrap(), [0, 1, 2]);
}

#[test]
fn pull_and_request_zero_demand_are_no_ops() {
    let (gpu, _lanes, mut streams, pool) = open_pool(&["a"]);
    let inbox = inbox::retire_inbox(&pool);
    retire_into(streams.remove(0), &pool, None, |_, _, _| {}).unwrap();
    gpu.run_until_idle();

    let mut pulled = 0usize;
    assert_eq!(pool.pull(&mut |_| pulled += 1, &mut |_| false, 0), 0);
    assert_eq!(pulled, 0);
    pool.request(0);
    assert_eq!(pool.in_flight(), 1);

    // Still deliverable once non-zero demand arrives.
    pool.request(1);
    inbox::run_delivered(&inbox);
    assert_eq!(pool.in_flight(), 0);
}

#[test]
fn retire_pool_spec_rejects_invalid_chunk_size_and_default_dead_letters_applies() {
    let gpu = FakeGpu::new();
    let (lanes, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();

    let err_zero = RetirePoolSpec::new(lanes.clone())
        .with_chunk_size(0)
        .expect_err("chunk_size 0 must be refused");
    assert!(matches!(err_zero, GpuError::Invalid(ref msg) if msg.contains('0')));

    let over = (MAX_SIZE as usize).saturating_add(1);
    let err_over = RetirePoolSpec::new(lanes.clone())
        .with_chunk_size(over)
        .expect_err("chunk_size > MAX_SIZE must be refused");
    assert!(matches!(err_over, GpuError::Invalid(_)));

    // Default dead-letter handle catches unrun continuations when `retire_into` passes `None`.
    let (dl_queue, dl_inbox) = sink_with_inbox();
    let dl_reasons = Arc::new(Mutex::new(Vec::new()));
    let dl_handle = DeadLetterHandle::new(dl_queue.clone(), {
        let dl_reasons = dl_reasons.clone();
        move |frame, reason| {
            dl_reasons.lock().unwrap().push(reason);
            drop(frame);
        }
    });
    let spec = RetirePoolSpec::new(lanes)
        .with_chunk_size(64)
        .unwrap()
        .with_dead_letters(dl_handle);
    let pool = RetirePool::<FakeStream>::unattached(spec).unwrap();
    retire_into(streams.remove(0), &pool, None, |_, _, _| {}).unwrap();
    pool.complete();
    gpu.run_until_idle();
    inbox::work(&dl_queue, &dl_inbox);
    assert_eq!(
        *dl_reasons.lock().unwrap(),
        [DeadLetterReason::SourceCompleted]
    );
}

#[test]
fn slot_notify_delivers_status_to_retire_slot() {
    let gpu = FakeGpu::new();
    let (_lanes, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let slot = Arc::new(RetireSlot::new());
    let notify = Arc::new(SlotNotify::new(slot.clone()));
    assert!(Arc::ptr_eq(notify.slot(), &slot));

    let seq = streams[0]
        .arm_retirement_notify(notify as Arc<dyn RetireNotify>)
        .unwrap();
    assert_eq!(seq, 0);
    assert!(!slot.arrived());

    gpu.run_until_idle();
    assert!(slot.arrived());
    assert_eq!(slot.status(), Some(0));
}

#[test]
fn cross_lane_declare_dead_releases_pending_via_pull_with_poisoned_status() {
    let gpu = FakeGpu::new();
    let (lanes, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let trigger_dead = Arc::new(AtomicBool::new(false));
    let spec = RetirePoolSpec::new(lanes.clone()).with_readiness({
        let trigger_dead = trigger_dead.clone();
        let lanes = lanes.clone();
        move || {
            if trigger_dead.load(Ordering::Acquire) {
                lanes.declare_dead();
            }
        }
    });
    let pool = RetirePool::<FakeStream>::unattached(spec).unwrap();
    let seen: SeenList = Arc::default();
    let seen_clone = seen.clone();
    retire_into(streams.remove(0), &pool, None, move |mut s, ticket, _| {
        let outcome = s.confirm_retired(ticket);
        seen_clone.lock().unwrap().push((ticket, outcome));
    })
    .unwrap();

    // Device is never stepped; pull sees nothing while lanes are alive.
    let mut frames = Vec::new();
    assert_eq!(pool.pull(&mut |f| frames.push(f), &mut |_| false, 4), 0);

    // Readiness check declares the lane pool dead; pull sweeps pending into ready.
    trigger_dead.store(true, Ordering::Release);
    assert_eq!(pool.pull(&mut |f| frames.push(f), &mut |_| false, 4), 1);
    for frame in frames {
        DefaultExecutor::new().run(frame);
    }

    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1);
    assert_eq!(seen[0].0.status(), POISONED_STATUS);
    assert_eq!(seen[0].1, Some(GpuError::DeclaredDead));
    assert_eq!(pool.in_flight(), 0);
}

#[test]
fn concurrent_notify_races_retire_into_with_no_loss_or_duplication() {
    const LANES: usize = if cfg!(miri) { 4 } else { 16 };
    const ROUNDS: usize = if cfg!(miri) { 2 } else { 8 };
    let lane_names: Vec<String> = (0..LANES).map(|i| format!("l{i}")).collect();
    let name_refs: Vec<&str> = lane_names.iter().map(String::as_str).collect();

    for _ in 0..ROUNDS {
        let gpu = FakeGpu::new();
        let (lanes, streams) = gpu
            .open_lanes(&name_refs, StreamOptions::default())
            .unwrap();
        let pool = RetirePool::<FakeStream, usize>::new(lanes);
        let inbox = inbox::retire_inbox(&pool);
        let ran: IdSet = Arc::default();
        let stop = AtomicBool::new(false);

        std::thread::scope(|scope| {
            let _stop_guard = StopOnDrop(&stop);

            // Stepper thread races `notify()` against `retire_into_with()` enrollment.
            scope.spawn(|| {
                while !stop.load(Ordering::Acquire) {
                    if !gpu.step() {
                        std::thread::yield_now();
                    }
                }
            });

            // Worker thread drains ready frames via both `pull()` and `request()`.
            scope.spawn(|| {
                let mut use_pull = true;
                while !stop.load(Ordering::Acquire) {
                    if use_pull {
                        let mut batch = Vec::new();
                        pool.pull(&mut |f| batch.push(f), &mut |_| false, 4);
                        for f in batch {
                            DefaultExecutor::new().run(f);
                        }
                    } else {
                        inbox::retire_work(&pool, &inbox);
                    }
                    use_pull = !use_pull;
                    std::thread::yield_now();
                }
            });

            for (id, stream) in streams.into_iter().enumerate() {
                let ran = ran.clone();
                retire_into_with(stream, id, &pool, None, move |mut s, id, ticket, _| {
                    assert_eq!(s.confirm_retired(ticket), None);
                    let inserted = ran.lock().unwrap().insert(id);
                    assert!(inserted, "duplicate execution for id {id}");
                })
                .unwrap();
            }

            wait_until("all retirements execute exactly once", || {
                ran.lock().unwrap().len() == LANES
            });
            stop.store(true, Ordering::Release);
        });

        let expected: HashSet<usize> = (0..LANES).collect();
        assert_eq!(*ran.lock().unwrap(), expected);
        assert_eq!(pool.in_flight(), 0);
    }
}

#[test]
fn concurrent_complete_races_notify_and_retire_into_with_exact_accounting() {
    const LANES: usize = if cfg!(miri) { 4 } else { 12 };
    const ROUNDS: usize = if cfg!(miri) { 3 } else { 16 };
    let lane_names: Vec<String> = (0..LANES).map(|i| format!("c{i}")).collect();
    let name_refs: Vec<&str> = lane_names.iter().map(String::as_str).collect();

    for _ in 0..ROUNDS {
        let gpu = FakeGpu::new();
        let (lanes, streams) = gpu
            .open_lanes(&name_refs, StreamOptions::default())
            .unwrap();
        let (dl_queue, dl_inbox) = sink_with_inbox();
        let dead_lettered: IdSet = Arc::default();
        let dl_handle = DeadLetterHandle::new(dl_queue.clone(), {
            let dead_lettered = dead_lettered.clone();
            move |mut frame, _| {
                let cont = frame
                    .downcast_mut::<Continuation<FakeStream, usize>>()
                    .expect("retire continuation letter");
                let (_stream, id) = cont.take().expect("non-empty continuation");
                let inserted = dead_lettered.lock().unwrap().insert(id);
                assert!(inserted, "duplicate dead-letter for id {id}");
            }
        });

        let spec = RetirePoolSpec::new(lanes).with_dead_letters(dl_handle);
        let pool = RetirePool::<FakeStream, usize>::unattached(spec).unwrap();
        let fired = Arc::new(AtomicUsize::new(0));
        assert!(
            pool.on_complete(Box::new({
                let fired = fired.clone();
                move || {
                    fired.fetch_add(1, Ordering::SeqCst);
                }
            }))
            .is_ok()
        );

        let ran: IdSet = Arc::default();
        let refused: IdSet = Arc::default();
        let stop = AtomicBool::new(false);
        let armed_one = AtomicBool::new(false);

        std::thread::scope(|scope| {
            let _stop_guard = StopOnDrop(&stop);

            // Stepper thread races callbacks against `complete()`.
            scope.spawn(|| {
                while !stop.load(Ordering::Acquire) {
                    if !gpu.step() {
                        std::thread::yield_now();
                    }
                }
            });

            // Completer waits until at least one arm attempt started, then forces `complete()`.
            scope.spawn(|| {
                wait_until("armer started", || armed_one.load(Ordering::Acquire));
                pool.complete();
            });

            // Worker drains via `pull()` until stopped.
            scope.spawn(|| {
                while !stop.load(Ordering::Acquire) {
                    let mut batch = Vec::new();
                    pool.pull(&mut |f| batch.push(f), &mut |_| false, 4);
                    for f in batch {
                        DefaultExecutor::new().run(f);
                    }
                    std::thread::yield_now();
                }
            });

            for (id, stream) in streams.into_iter().enumerate() {
                armed_one.store(true, Ordering::Release);
                let ran = ran.clone();
                if let Err(err) =
                    retire_into_with(stream, id, &pool, None, move |mut s, id, ticket, _| {
                        let _ = s.confirm_retired(ticket);
                        let inserted = ran.lock().unwrap().insert(id);
                        assert!(inserted, "duplicate execution for id {id}");
                    })
                {
                    let inserted = refused.lock().unwrap().insert(err.state);
                    assert!(inserted, "duplicate refusal for id {}", err.state);
                }
            }

            wait_until("pool completes and fires on_complete", || {
                pool.is_complete() && fired.load(Ordering::Acquire) == 1
            });
            stop.store(true, Ordering::Release);
        });

        gpu.run_until_idle();
        inbox::work(&dl_queue, &dl_inbox);

        assert!(pool.is_complete());
        assert_eq!(pool.in_flight(), 0);
        assert_eq!(fired.load(Ordering::SeqCst), 1);

        let ran = ran.lock().unwrap();
        let dead = dead_lettered.lock().unwrap();
        let refd = refused.lock().unwrap();
        assert!(ran.is_disjoint(&dead), "ran and dead_lettered overlap");
        assert!(ran.is_disjoint(&refd), "ran and refused overlap");
        assert!(dead.is_disjoint(&refd), "dead_lettered and refused overlap");
        let mut union: HashSet<usize> = HashSet::new();
        union.extend(ran.iter().copied());
        union.extend(dead.iter().copied());
        union.extend(refd.iter().copied());
        let expected: HashSet<usize> = (0..LANES).collect();
        assert_eq!(union, expected, "every stream must be accounted for once");
    }
}

#[test]
fn concurrent_complete_gracefully_races_retire_into_pull_request_and_complete() {
    const LANES: usize = if cfg!(miri) { 4 } else { 12 };
    const ROUNDS: usize = if cfg!(miri) { 2 } else { 12 };
    let lane_names: Vec<String> = (0..LANES).map(|i| format!("g{i}")).collect();
    let name_refs: Vec<&str> = lane_names.iter().map(String::as_str).collect();

    for round in 0..ROUNDS {
        let escalate = round % 2 == 1;
        let gpu = FakeGpu::new();
        let (lanes, streams) = gpu
            .open_lanes(&name_refs, StreamOptions::default())
            .unwrap();
        let (dl_queue, dl_inbox) = sink_with_inbox();
        let dead_lettered: IdSet = Arc::default();
        let dl_handle = DeadLetterHandle::new(dl_queue.clone(), {
            let dead_lettered = dead_lettered.clone();
            move |mut frame, _| {
                let cont = frame
                    .downcast_mut::<Continuation<FakeStream, usize>>()
                    .expect("retire continuation letter");
                let (_stream, id) = cont.take().expect("non-empty continuation");
                let inserted = dead_lettered.lock().unwrap().insert(id);
                assert!(inserted, "duplicate dead-letter for id {id}");
            }
        });

        let spec = RetirePoolSpec::new(lanes).with_dead_letters(dl_handle);
        let pool = RetirePool::<FakeStream, usize>::unattached(spec).unwrap();
        let inbox = inbox::retire_inbox(&pool);
        let fired = Arc::new(AtomicUsize::new(0));
        assert!(
            pool.on_complete(Box::new({
                let fired = fired.clone();
                move || {
                    fired.fetch_add(1, Ordering::SeqCst);
                }
            }))
            .is_ok()
        );

        let ran: IdSet = Arc::default();
        let refused: IdSet = Arc::default();
        let stop = AtomicBool::new(false);
        let armed_one = AtomicBool::new(false);

        std::thread::scope(|scope| {
            let _stop_guard = StopOnDrop(&stop);

            scope.spawn(|| {
                while !stop.load(Ordering::Acquire) {
                    if !gpu.step() {
                        std::thread::yield_now();
                    }
                }
            });

            scope.spawn(|| {
                wait_until("armer started", || armed_one.load(Ordering::Acquire));
                pool.complete_gracefully();
                if escalate {
                    std::thread::yield_now();
                    pool.complete();
                }
            });

            scope.spawn(|| {
                let mut use_pull = true;
                while !stop.load(Ordering::Acquire) {
                    if use_pull {
                        let mut batch = Vec::new();
                        pool.pull(&mut |f| batch.push(f), &mut |_| false, 2);
                        for f in batch {
                            DefaultExecutor::new().run(f);
                        }
                    } else {
                        inbox::retire_work(&pool, &inbox);
                    }
                    use_pull = !use_pull;
                    std::thread::yield_now();
                }
            });

            for (id, stream) in streams.into_iter().enumerate() {
                armed_one.store(true, Ordering::Release);
                let ran = ran.clone();
                if let Err(err) =
                    retire_into_with(stream, id, &pool, None, move |mut s, id, ticket, _| {
                        let _ = s.confirm_retired(ticket);
                        let inserted = ran.lock().unwrap().insert(id);
                        assert!(inserted, "duplicate execution for id {id}");
                    })
                {
                    let inserted = refused.lock().unwrap().insert(err.state);
                    assert!(inserted, "duplicate refusal for id {}", err.state);
                }
            }

            wait_until("graceful/escalated pool completes", || {
                pool.is_complete() && fired.load(Ordering::Acquire) == 1
            });
            stop.store(true, Ordering::Release);
        });

        gpu.run_until_idle();
        inbox::run_delivered(&inbox);
        inbox::work(&dl_queue, &dl_inbox);

        assert!(pool.is_complete());
        assert_eq!(pool.in_flight(), 0);
        assert_eq!(fired.load(Ordering::SeqCst), 1);

        let ran = ran.lock().unwrap();
        let dead = dead_lettered.lock().unwrap();
        let refd = refused.lock().unwrap();
        assert!(ran.is_disjoint(&dead), "ran and dead_lettered overlap");
        assert!(ran.is_disjoint(&refd), "ran and refused overlap");
        assert!(dead.is_disjoint(&refd), "dead_lettered and refused overlap");
        let mut union: HashSet<usize> = HashSet::new();
        union.extend(ran.iter().copied());
        union.extend(dead.iter().copied());
        union.extend(refd.iter().copied());
        let expected: HashSet<usize> = (0..LANES).collect();
        assert_eq!(union, expected, "every stream must be accounted for once");
    }
}

#[test]
fn concurrent_declare_dead_races_notify_with_exact_once_delivery() {
    const LANES: usize = if cfg!(miri) { 4 } else { 12 };
    const ROUNDS: usize = if cfg!(miri) { 2 } else { 12 };
    let lane_names: Vec<String> = (0..LANES).map(|i| format!("d{i}")).collect();
    let name_refs: Vec<&str> = lane_names.iter().map(String::as_str).collect();

    for _ in 0..ROUNDS {
        let gpu = FakeGpu::new();
        let (lanes, streams) = gpu
            .open_lanes(&name_refs, StreamOptions::default())
            .unwrap();
        let pool = RetirePool::<FakeStream, usize>::new(lanes.clone());
        let ran: IdSet = Arc::default();

        for (id, stream) in streams.into_iter().enumerate() {
            let ran = ran.clone();
            retire_into_with(stream, id, &pool, None, move |mut s, id, ticket, _| {
                let outcome = s.confirm_retired(ticket);
                assert!(
                    outcome.is_none() || outcome == Some(GpuError::DeclaredDead),
                    "unexpected outcome for id {id}: {outcome:?}"
                );
                let inserted = ran.lock().unwrap().insert(id);
                assert!(inserted, "duplicate execution for id {id}");
            })
            .unwrap();
        }

        let stop = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let _stop_guard = StopOnDrop(&stop);

            // Stepper races driver callbacks against `lanes.declare_dead()`.
            scope.spawn(|| {
                while !stop.load(Ordering::Acquire) {
                    if !gpu.step() {
                        std::thread::yield_now();
                    }
                }
            });

            // Health-check thread declares the lane pool dead concurrently.
            scope.spawn(|| {
                std::thread::yield_now();
                lanes.declare_dead();
            });

            // Worker drains via `pull()` until every stream has executed once.
            scope.spawn(|| {
                while !stop.load(Ordering::Acquire) {
                    let mut batch = Vec::new();
                    pool.pull(&mut |f| batch.push(f), &mut |_| false, 4);
                    for f in batch {
                        DefaultExecutor::new().run(f);
                    }
                    std::thread::yield_now();
                }
            });

            wait_until("all lanes delivered once under declare_dead race", || {
                ran.lock().unwrap().len() == LANES
            });
            stop.store(true, Ordering::Release);
        });

        let expected: HashSet<usize> = (0..LANES).collect();
        assert_eq!(*ran.lock().unwrap(), expected);
        assert_eq!(pool.in_flight(), 0);
    }
}
