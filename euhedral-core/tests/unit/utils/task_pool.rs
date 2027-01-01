use super::*;
use euhedral_data_structures::sync::HotScope;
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
fn shutdown_runs_queued_jobs() {
    let pool = TaskPool::new("pool-test", 1);
    let (gate_tx, gate_rx) = mpsc::channel::<()>();
    let (entered_tx, entered_rx) = mpsc::channel::<()>();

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
        let done_tx = done_tx.clone();
        assert!(
            pool.execute(move || {
                let _ = done_tx.send(id);
            })
            .is_ok()
        );
    }

    pool.shutdown();

    gate_tx.send(()).unwrap();
    for _ in 0..4 {
        done_rx.recv_timeout(HANG_GUARD).unwrap();
    }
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
fn a_chain_wake_runs_the_next_task_on_a_parked_worker() {
    let pool = TaskPool::new("pool-contended", 2);

    let held = claim_when_all_parked(&pool.shared, "both workers parked and jobs_consumer free");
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
