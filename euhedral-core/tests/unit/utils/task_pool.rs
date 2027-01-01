use super::*;
use euhedral_data_structures::sync::HotScope;
use std::collections::HashSet;
#[allow(clippy::disallowed_types, reason = "test fixture")]
use std::sync::Mutex;
#[allow(clippy::disallowed_types, reason = "test fixture")]
use std::sync::mpsc;
use std::time::{Duration, Instant};

const HANG_GUARD: Duration = Duration::from_secs(10);

#[allow(clippy::disallowed_methods, reason = "test hang guard")]
fn wait_until(what: &str, mut condition: impl FnMut() -> bool) {
    let deadline = Instant::now() + HANG_GUARD;
    while !condition() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::yield_now();
    }
}

#[allow(clippy::disallowed_methods, reason = "test hang guard")]
fn claim_when_all_parked<'a>(
    shared: &'a Shared,
    what: &str,
) -> ClaimGuard<'a, Consumer<Task, Single>> {
    let deadline = Instant::now() + HANG_GUARD;
    loop {
        if shared
            .workers
            .iter()
            .all(|slot| slot.parked.load(Ordering::SeqCst))
            && let Some(guard) = shared.jobs_consumer.try_claim()
        {
            return guard;
        }
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::yield_now();
    }
}

#[test]
fn runs_tasks_on_its_named_threads() {
    let pool = TaskPool::new("pool-test", 2);
    let (sender, receiver) = mpsc::channel();
    assert!(
        pool.execute(move || sender
            .send(thread::current().name().map(str::to_owned))
            .unwrap())
            .is_ok()
    );
    assert_eq!(
        receiver.recv_timeout(HANG_GUARD).unwrap().as_deref(),
        Some("pool-test")
    );
}

#[test]
fn runs_tasks_concurrently_up_to_its_size() {
    const WORKERS: usize = 3;
    let pool = TaskPool::new("pool-test", WORKERS);
    let arrived = Arc::new(AtomicUsize::new(0));
    let release = Arc::new(AtomicBool::new(false));
    let finished = Arc::new(AtomicUsize::new(0));
    struct ReleaseOnDrop(Arc<AtomicBool>);
    impl Drop for ReleaseOnDrop {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    let _guard = ReleaseOnDrop(Arc::clone(&release));

    for _ in 0..WORKERS {
        let arrived = Arc::clone(&arrived);
        let release = Arc::clone(&release);
        let finished = Arc::clone(&finished);
        assert!(
            pool.execute(move || {
                arrived.fetch_add(1, Ordering::AcqRel);
                wait_until("concurrent release gate", || {
                    release.load(Ordering::Acquire)
                });
                finished.fetch_add(1, Ordering::AcqRel);
            })
            .is_ok()
        );
    }
    wait_until("all three workers inside tasks concurrently", || {
        arrived.load(Ordering::Acquire) == WORKERS
    });
    release.store(true, Ordering::Release);
    wait_until("all three concurrent tasks to finish", || {
        finished.load(Ordering::Acquire) == WORKERS
    });
}

#[test]
fn a_panicking_task_does_not_stop_the_pool() {
    let pool = TaskPool::new("pool-test", 1);
    assert!(pool.execute(|| panic!("task failed")).is_ok());
    let (sender, receiver) = mpsc::channel();
    assert!(pool.execute(move || sender.send(()).unwrap()).is_ok());
    receiver.recv_timeout(HANG_GUARD).unwrap();
}

#[test]
fn the_same_worker_runs_the_next_job_after_panic_payload_cleanup_panics() {
    struct Payload(mpsc::Sender<thread::ThreadId>);
    impl Drop for Payload {
        fn drop(&mut self) {
            self.0.send(thread::current().id()).unwrap();
            panic!("payload cleanup failed");
        }
    }

    let pool = TaskPool::new("pool-test", 1);
    let (gate, queued) = mpsc::channel();
    let (dropped, cleanup) = mpsc::channel();
    let (ran, successor) = mpsc::channel();
    assert!(
        pool.execute(move || {
            queued
                .recv_timeout(HANG_GUARD)
                .expect("successor was never queued");
            panic::panic_any(Payload(dropped));
        })
        .is_ok()
    );
    assert!(
        pool.execute(move || ran.send(thread::current().id()).unwrap())
            .is_ok()
    );
    gate.send(()).unwrap();
    drop(pool);
    let worker = cleanup
        .recv_timeout(HANG_GUARD)
        .expect("panic payload was never dropped");
    assert_eq!(
        successor
            .recv_timeout(HANG_GUARD)
            .expect("the queued successor never ran"),
        worker
    );
}

#[test]
fn shutdown_runs_queued_jobs_and_refuses_later_submissions() {
    let pool = TaskPool::new("pool-test", 1);
    let (gate_tx, gate_rx) = mpsc::channel::<()>();
    let (entered_tx, entered_rx) = mpsc::channel::<()>();
    let ran = Arc::new(Mutex::new(Vec::new()));

    assert!(
        pool.execute(move || {
            entered_tx.send(()).unwrap();
            gate_rx.recv_timeout(HANG_GUARD).unwrap();
        })
        .is_ok()
    );
    entered_rx.recv_timeout(HANG_GUARD).unwrap();

    let (done_tx, done_rx) = mpsc::channel();
    for id in 0..4usize {
        let ran = Arc::clone(&ran);
        let done_tx = done_tx.clone();
        assert!(
            pool.execute(move || {
                ran.lock().unwrap().push(id);
                let _ = done_tx.send(id);
            })
            .is_ok()
        );
    }

    pool.shutdown();

    // Refusal contract: a rejected task is returned untouched without running.
    let refused_ran = Arc::new(AtomicBool::new(false));
    let refused_flag = Arc::clone(&refused_ran);
    let returned = pool
        .execute(move || refused_flag.store(true, Ordering::SeqCst))
        .expect_err("a shut-down pool refuses new tasks");
    assert!(
        !refused_ran.load(Ordering::SeqCst),
        "refused task must not have run"
    );
    returned();
    assert!(
        refused_ran.load(Ordering::SeqCst),
        "returned task is the caller's intact closure"
    );

    gate_tx.send(()).unwrap();
    for _ in 0..4 {
        done_rx.recv_timeout(HANG_GUARD).unwrap();
    }
    assert_eq!(*ran.lock().unwrap(), [0, 1, 2, 3]);
}

#[test]
fn a_shut_down_pool_runs_tasks_inline() {
    let pool = TaskPool::new("pool-test", 1);
    pool.shutdown();
    let ran = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&ran);
    pool.execute_or_run(move || flag.store(true, Ordering::SeqCst));
    assert!(ran.load(Ordering::SeqCst));
}

#[test]
fn jobs_from_4_submitters_each_run_once() {
    const SUBMITTERS: usize = 4;
    const PER_SUBMITTER: usize = 250;
    const TOTAL: usize = SUBMITTERS * PER_SUBMITTER;

    let pool = TaskPool::new("pool-submitters", 4);
    let seen = Arc::new(Mutex::new(Vec::with_capacity(TOTAL)));
    let completed = Arc::new(AtomicUsize::new(0));

    thread::scope(|scope| {
        for submitter in 0..SUBMITTERS {
            let pool = &pool;
            let seen = Arc::clone(&seen);
            let completed = Arc::clone(&completed);
            scope.spawn(move || {
                let _hot = HotScope::enter();
                for step in 0..PER_SUBMITTER {
                    let id = submitter * PER_SUBMITTER + step;
                    let seen = Arc::clone(&seen);
                    let completed = Arc::clone(&completed);
                    assert!(
                        pool.execute(move || {
                            seen.lock().unwrap().push(id);
                            completed.fetch_add(1, Ordering::AcqRel);
                        })
                        .is_ok()
                    );
                }
            });
        }
    });

    wait_until("every submitted job to run", || {
        completed.load(Ordering::Acquire) == TOTAL
    });
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), TOTAL);
    let unique: HashSet<usize> = seen.iter().copied().collect();
    assert_eq!(unique.len(), TOTAL, "every job id ran exactly once");
}

#[test]
fn idle_pool_wakes_and_runs_new_job() {
    let pool = TaskPool::new("pool-idle", 2);
    wait_until("every worker to enter parked state", || {
        pool.shared
            .workers
            .iter()
            .all(|slot| slot.parked.load(Ordering::SeqCst))
    });

    let (done_tx, done_rx) = mpsc::channel();
    {
        let _hot = HotScope::enter();
        assert!(pool.execute(move || done_tx.send(42usize).unwrap()).is_ok());
    }
    assert_eq!(done_rx.recv_timeout(HANG_GUARD).unwrap(), 42);
}

#[test]
fn concurrent_submissions_racing_shutdown_either_run_once_or_are_returned() {
    const SUBMITTERS: usize = 4;
    const PER_SUBMITTER: usize = 200;
    const TOTAL: usize = SUBMITTERS * PER_SUBMITTER;

    let pool = TaskPool::new("pool-race", 2);
    let ran = Arc::new(Mutex::new(Vec::with_capacity(TOTAL)));
    let refused = Arc::new(Mutex::new(Vec::new()));
    let accepted = Arc::new(AtomicUsize::new(0));
    let completed = Arc::new(AtomicUsize::new(0));

    thread::scope(|scope| {
        for submitter in 0..SUBMITTERS {
            let pool = &pool;
            let ran = Arc::clone(&ran);
            let refused = Arc::clone(&refused);
            let accepted = Arc::clone(&accepted);
            let completed = Arc::clone(&completed);
            scope.spawn(move || {
                for step in 0..PER_SUBMITTER {
                    let id = submitter * PER_SUBMITTER + step;
                    let ran_inner = Arc::clone(&ran);
                    let completed_inner = Arc::clone(&completed);
                    match pool.execute(move || {
                        ran_inner.lock().unwrap().push(id);
                        completed_inner.fetch_add(1, Ordering::AcqRel);
                    }) {
                        Ok(()) => {
                            accepted.fetch_add(1, Ordering::AcqRel);
                        }
                        Err(_returned) => {
                            refused.lock().unwrap().push(id);
                        }
                    }
                    if submitter == 0 && step == PER_SUBMITTER / 2 {
                        pool.shutdown();
                    }
                }
            });
        }
    });

    let expected_ran = accepted.load(Ordering::Acquire);
    wait_until("all accepted jobs to finish after shutdown", || {
        completed.load(Ordering::Acquire) == expected_ran
    });

    let ran = ran.lock().unwrap();
    let refused = refused.lock().unwrap();
    assert_eq!(ran.len(), expected_ran);
    assert_eq!(ran.len() + refused.len(), TOTAL);
    let mut all = HashSet::with_capacity(TOTAL);
    for &id in ran.iter().chain(refused.iter()) {
        assert!(
            all.insert(id),
            "job {id} was duplicated or both ran and refused"
        );
    }
    assert_eq!(all.len(), TOTAL);
}

#[test]
fn contended_consumer_claim_never_strands_submitted_tasks() {
    let pool = TaskPool::new("pool-contended", 2);

    // Part 1: holder clears `needs_poll`, observes an empty queue, and pauses before
    // `release_seq_cst()` while a submitter offers a task and wakes a peer. The peer hits a
    // contended `try_claim()`, sets `needs_poll = true`, and either wins its pre-park retry
    // after release or parks leaving `needs_poll == true` for the holder's post-release
    // re-check; in either interleaving the task runs instead of being stranded.
    let mut held = claim_when_all_parked(
        &pool.shared,
        "both workers parked and jobs_consumer free initially",
    );
    pool.shared.needs_poll.swap(false, Ordering::SeqCst);
    assert!(held.poll().is_none());

    let (t1_tx, t1_rx) = mpsc::channel();
    assert!(pool.execute(move || t1_tx.send(1usize).unwrap()).is_ok());
    wait_until(
        "woken worker to fail contended try_claim and re-park",
        || {
            pool.shared
                .workers
                .iter()
                .all(|slot| slot.parked.load(Ordering::SeqCst))
        },
    );
    assert!(
        t1_rx.try_recv().is_err(),
        "task cannot be polled while jobs_consumer is held"
    );

    held.release_seq_cst();
    if pool.shared.needs_poll.load(Ordering::SeqCst)
        && let Some(guard) = pool.shared.jobs_consumer.try_claim()
        && let PollOutcome::Task(t1) = pool.shared.poll_claimed(guard, notify)
    {
        t1();
    }
    assert_eq!(t1_rx.recv_timeout(HANG_GUARD).unwrap(), 1);

    // Part 2: two tasks are submitted while `jobs_consumer` is held and both woken workers
    // contend and re-park. When `poll_claimed` takes the first task, it sets `needs_poll` and
    // chain-wakes a parked pool worker, which drains and runs the second task without delay.
    let held = claim_when_all_parked(
        &pool.shared,
        "both workers parked and jobs_consumer free before chain-wake test",
    );
    let (first_tx, first_rx) = mpsc::channel();
    let (second_tx, second_rx) = mpsc::channel();
    assert!(
        pool.execute(move || first_tx.send(10usize).unwrap())
            .is_ok()
    );
    assert!(
        pool.execute(move || second_tx.send(20usize).unwrap())
            .is_ok()
    );
    wait_until(
        "both woken workers to contend on jobs_consumer and re-park",
        || {
            pool.shared
                .workers
                .iter()
                .all(|slot| slot.parked.load(Ordering::SeqCst))
        },
    );
    assert!(first_rx.try_recv().is_err());
    assert!(second_rx.try_recv().is_err());

    let PollOutcome::Task(first) = pool.shared.poll_claimed(held, notify) else {
        panic!("first task must be polled");
    };
    assert_eq!(
        second_rx.recv_timeout(HANG_GUARD).unwrap(),
        20,
        "chain-wake must wake a pool worker to run the queued second task"
    );
    first();
    assert_eq!(first_rx.recv_timeout(HANG_GUARD).unwrap(), 10);
}
