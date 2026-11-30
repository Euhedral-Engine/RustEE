use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, OnceLock};
use std::thread::{self, Thread};

const JOB_CHUNK_SIZE: usize = 64;
const JOB_POOLED_CHUNKS: usize = 4;

/// High bit of [`Shared::state`]: set once [`TaskPool::shutdown`] has been called.
const CLOSED_BIT: u64 = 1 << 63;
/// Low 63 bits of [`Shared::state`]: count of `execute` calls currently offering into the queue.
const ACTIVE_MASK: u64 = !CLOSED_BIT;

pub(crate) type Task = Box<dyn FnOnce() + Send>;

struct WorkerSlot {
    /// Populated by both the spawner and the worker at entry before `parked` can ever become true.
    thread: OnceLock<Thread>,
    /// Whether this worker is parked (or entering its pre-park re-check) and awaiting an unpark.
    parked: AtomicBool,
}

impl WorkerSlot {
    fn new() -> Self {
        Self {
            thread: OnceLock::new(),
            parked: AtomicBool::new(false),
        }
    }
}

struct Shared {
    state: AtomicU64,
    jobs_producer: Producer<Task, Multi>,
    jobs_consumer: Consumer<Task, Multi>,
    workers: Box<[WorkerSlot]>,
    wake_cursor: AtomicUsize,
}

impl Shared {
    /// Unparks one parked worker, if any, using a round-robin starting offset.
    ///
    /// Issues a `SeqCst` fence before scanning `parked` flags so that a prior job offer or
    /// consumer-lock release is ordered before observing `parked`, pairing with the worker's
    /// `parked.store(true, SeqCst)` + `fence(SeqCst)` + final poll.
    fn wake_one(&self) {
        fence(Ordering::SeqCst);
        let len = self.workers.len();
        if len == 0 {
            return;
        }
        let start = self.wake_cursor.fetch_add(1, Ordering::Relaxed) % len;
        for offset in 0..len {
            let slot = &self.workers[(start + offset) % len];
            if slot.parked.load(Ordering::SeqCst)
                && slot
                    .parked
                    .compare_exchange(true, false, Ordering::AcqRel, Ordering::Relaxed)
                    .is_ok()
            {
                if let Some(thread) = slot.thread.get() {
                    thread.unpark();
                }
                return;
            }
        }
    }

    /// Unparks every spawned worker unconditionally (used on shutdown and worker shutdown exit).
    fn wake_all(&self) {
        fence(Ordering::SeqCst);
        for slot in &self.workers {
            slot.parked.store(false, Ordering::Release);
            if let Some(thread) = slot.thread.get() {
                thread.unpark();
            }
        }
    }
}

/// A fixed set of named threads running submitted tasks lock-free on the submission and dispatch
/// paths.
///
/// A panicking task is logged and the thread moves on. [`shutdown`](Self::shutdown) stops taking
/// new tasks and lets every queued task finish.
pub(crate) struct TaskPool {
    shared: Arc<Shared>,
}

impl TaskPool {
    /// A pool of `threads` threads (at least one) named `name`.
    pub(crate) fn new(name: &str, threads: usize) -> Self {
        let count = threads.max(1);
        let queue = MpmcQueue::with_pool(JOB_CHUNK_SIZE, JOB_POOLED_CHUNKS);
        let workers: Box<[WorkerSlot]> = (0..count).map(|_| WorkerSlot::new()).collect();
        let shared = Arc::new(Shared {
            state: AtomicU64::new(0),
            jobs_producer: queue.producer(),
            jobs_consumer: queue.consumer(),
            workers,
            wake_cursor: AtomicUsize::new(0),
        });
        let mut spawned = 0usize;
        for index in 0..count {
            let worker_shared = Arc::clone(&shared);
            match thread::Builder::new()
                .name(name.to_string())
                .spawn(move || work(&worker_shared, index))
            {
                Ok(handle) => {
                    let _ = shared.workers[index].thread.set(handle.thread().clone());
                    spawned += 1;
                }
                Err(error) => {
                    log::error!("could not start a {name} thread: {error}");
                }
            }
        }
        if spawned == 0 {
            shared.state.store(CLOSED_BIT, Ordering::Release);
        }
        Self { shared }
    }

    /// Queues `task`, or hands it back untouched once the pool is shut down.
    pub(crate) fn execute(&self, task: impl FnOnce() + Send + 'static) -> Result<(), Task> {
        let mut state = self.shared.state.load(Ordering::Acquire);
        loop {
            if state & CLOSED_BIT != 0 {
                return Err(Box::new(task));
            }
            match self.shared.state.compare_exchange_weak(
                state,
                state + 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(actual) => state = actual,
            }
        }
        let offered = self.shared.jobs_producer.offer(Box::new(task));
        debug_assert!(offered.is_ok(), "an unbounded job queue accepts every task");
        let prev = self.shared.state.fetch_sub(1, Ordering::SeqCst);
        if prev & CLOSED_BIT != 0 && prev & ACTIVE_MASK == 1 {
            // Last in-flight submitter finishing after `shutdown`: wake every worker that may have
            // parked while waiting for `active_submits` to reach zero.
            self.shared.wake_all();
        } else {
            self.shared.wake_one();
        }
        Ok(())
    }

    /// Runs `task` on the pool, or on the calling thread once the pool is shut down.
    pub(crate) fn execute_or_run(&self, task: impl FnOnce() + Send + 'static) {
        if let Err(task) = self.execute(task) {
            task();
        }
    }

    /// Stops taking tasks; every already-queued or in-flight task still runs.
    pub(crate) fn shutdown(&self) {
        let prev = self.shared.state.fetch_or(CLOSED_BIT, Ordering::SeqCst);
        if prev & CLOSED_BIT == 0 {
            self.shared.wake_all();
        }
    }
}

impl Drop for TaskPool {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn run_task(task: Task) {
    if panic::catch_unwind(AssertUnwindSafe(task)).is_err() {
        log::error!("a pooled task panicked");
    }
}

fn work(shared: &Shared, index: usize) {
    let slot = &shared.workers[index];
    let _ = slot.thread.set(thread::current());
    loop {
        if let Some(task) = shared.jobs_consumer.poll() {
            if !shared.jobs_consumer.is_empty() {
                shared.wake_one();
            }
            run_task(task);
            continue;
        }

        // Publish our intent to park before the final poll (Dekker pair with submitters'
        // `fetch_sub(SeqCst)` + `wake_one` and peers' `poll` + `wake_one`).
        slot.parked.store(true, Ordering::SeqCst);
        fence(Ordering::SeqCst);

        if let Some(task) = shared.jobs_consumer.poll() {
            let stolen_wake = !slot.parked.swap(false, Ordering::SeqCst);
            if stolen_wake || !shared.jobs_consumer.is_empty() {
                shared.wake_one();
            }
            run_task(task);
            continue;
        }

        let state = shared.state.load(Ordering::SeqCst);
        if state & CLOSED_BIT != 0 && state & ACTIVE_MASK == 0 && shared.jobs_consumer.is_empty() {
            slot.parked.store(false, Ordering::Relaxed);
            // Wake any peer that parked while another worker briefly held the multi-consumer lock
            // on the last queued task.
            shared.wake_all();
            return;
        }

        #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
        thread::park();
        slot.parked.store(false, Ordering::SeqCst);
    }
}

#[cfg(test)]
mod tests {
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
                .all(|slot| slot.parked.load(Ordering::Acquire))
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
}
