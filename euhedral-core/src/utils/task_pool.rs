//! Fixed-size pool of named worker threads with lock-free submission and dispatch.

use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard};
use std::fmt;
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

/// A heap-allocated one-shot closure run by a [`TaskPool`].
pub type Task = Box<dyn FnOnce() + Send>;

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
    jobs_consumer: ClaimCell<Consumer<Task, Single>>,
    /// Dekker hand-off flag set after a producer publishes a task or when a worker contends on
    /// `jobs_consumer`, and cleared by the claim holder right before polling.
    needs_poll: AtomicBool,
    workers: Box<[WorkerSlot]>,
    wake_cursor: AtomicUsize,
}

impl Shared {
    /// Unparks one parked worker, if any, using a round-robin starting offset.
    ///
    /// Issues a `SeqCst` fence before scanning `parked` flags so that a prior `needs_poll` store
    /// or `ClaimCell` release is ordered before observing `parked`, pairing with the worker's
    /// `parked.store(true, SeqCst)` and Dekker re-check.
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
/// Thread safe. A panicking task is logged and the thread moves on. [`shutdown`](Self::shutdown)
/// stops taking new tasks and lets every queued task finish.
pub struct TaskPool {
    shared: Arc<Shared>,
}

impl TaskPool {
    /// Creates a pool of `threads.max(1)` threads named `name`.
    ///
    /// If `threads == 0`, one worker thread is started. If every thread fails to spawn (or `name`
    /// contains a NUL byte), the pool starts shut down so [`execute`](Self::execute) returns tasks
    /// untouched and [`execute_or_run`](Self::execute_or_run) runs them on the calling thread.
    pub fn new(name: &str, threads: usize) -> Self {
        let count = threads.max(1);
        let (_, queue_producer, queue_consumer) =
            MpscQueue::with_pool_and_handles(JOB_CHUNK_SIZE, JOB_POOLED_CHUNKS);
        let workers: Box<[WorkerSlot]> = (0..count).map(|_| WorkerSlot::new()).collect();
        let shared = Arc::new(Shared {
            state: AtomicU64::new(0),
            jobs_producer: queue_producer,
            jobs_consumer: ClaimCell::new(queue_consumer),
            needs_poll: AtomicBool::new(false),
            workers,
            wake_cursor: AtomicUsize::new(0),
        });
        let mut spawned = 0usize;
        if name.contains('\0') {
            log::error!("could not start task pool: thread name contains NUL byte");
        } else {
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
        }
        if spawned == 0 {
            shared.state.store(CLOSED_BIT, Ordering::Release);
        }
        Self { shared }
    }

    /// Queues `task`, or hands it back untouched once the pool is shut down.
    pub fn execute(&self, task: impl FnOnce() + Send + 'static) -> Result<(), Task> {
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
        self.shared.needs_poll.swap(true, Ordering::SeqCst);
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
    pub fn execute_or_run(&self, task: impl FnOnce() + Send + 'static) {
        if let Err(task) = self.execute(task) {
            task();
        }
    }

    /// Stops taking tasks; every already-queued or in-flight task still runs.
    pub fn shutdown(&self) {
        let prev = self.shared.state.fetch_or(CLOSED_BIT, Ordering::SeqCst);
        if prev & CLOSED_BIT == 0 {
            self.shared.needs_poll.swap(true, Ordering::SeqCst);
            self.shared.wake_all();
        }
    }
}

impl fmt::Debug for TaskPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TaskPool")
            .field("workers", &self.shared.workers.len())
            .field(
                "closed",
                &(self.shared.state.load(Ordering::Relaxed) & CLOSED_BIT != 0),
            )
            .finish()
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

enum PollOutcome {
    Task(Task),
    Empty { shutdown_ready: bool },
}

fn poll_claimed(shared: &Shared, mut guard: ClaimGuard<'_, Consumer<Task, Single>>) -> PollOutcome {
    shared.needs_poll.swap(false, Ordering::SeqCst);
    if let Some(task) = guard.poll() {
        let has_more = !guard.is_empty();
        if has_more {
            shared.needs_poll.swap(true, Ordering::SeqCst);
        }
        guard.release_seq_cst();
        if has_more || shared.needs_poll.load(Ordering::SeqCst) {
            shared.wake_one();
        }
        return PollOutcome::Task(task);
    }
    let state = shared.state.load(Ordering::SeqCst);
    let shutdown_ready = state & CLOSED_BIT != 0 && state & ACTIVE_MASK == 0 && guard.is_empty();
    guard.release_seq_cst();
    PollOutcome::Empty { shutdown_ready }
}

fn park_worker(slot: &WorkerSlot) {
    #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
    thread::park();
    slot.parked.store(false, Ordering::SeqCst);
}

fn work(shared: &Shared, index: usize) {
    let slot = &shared.workers[index];
    let _ = slot.thread.set(thread::current());
    loop {
        if let Some(guard) = shared.jobs_consumer.try_claim() {
            match poll_claimed(shared, guard) {
                PollOutcome::Task(task) => {
                    run_task(task);
                    continue;
                }
                PollOutcome::Empty {
                    shutdown_ready: true,
                } => {
                    shared.wake_all();
                    return;
                }
                PollOutcome::Empty {
                    shutdown_ready: false,
                } => {}
            }
            if shared.needs_poll.load(Ordering::SeqCst) {
                continue;
            }
            // Publish intent to park before re-checking `needs_poll` and shutdown state (Dekker
            // pair with submitters' `needs_poll.swap(true, SeqCst)` + `wake_one()` and
            // `shutdown()`'s `CLOSED_BIT` + `wake_all()`).
            slot.parked.store(true, Ordering::SeqCst);
            let state = shared.state.load(Ordering::SeqCst);
            if shared.needs_poll.load(Ordering::SeqCst)
                || (state & CLOSED_BIT != 0 && state & ACTIVE_MASK == 0)
            {
                slot.parked.store(false, Ordering::SeqCst);
                continue;
            }
            park_worker(slot);
            continue;
        }

        // Another worker holds `jobs_consumer`. Signal `needs_poll` and publish intent to park,
        // then retry `try_claim()` once. If the retry still fails, the current holder has not yet
        // run `release_seq_cst()`, so it will observe `needs_poll == true` (or already ran
        // `poll()` after our signal) and re-poll or chain-wake a parked peer.
        shared.needs_poll.swap(true, Ordering::SeqCst);
        slot.parked.store(true, Ordering::SeqCst);
        if let Some(guard) = shared.jobs_consumer.try_claim() {
            slot.parked.store(false, Ordering::SeqCst);
            match poll_claimed(shared, guard) {
                PollOutcome::Task(task) => run_task(task),
                PollOutcome::Empty {
                    shutdown_ready: true,
                } => {
                    shared.wake_all();
                    return;
                }
                PollOutcome::Empty {
                    shutdown_ready: false,
                } => {}
            }
            continue;
        }
        park_worker(slot);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/utils/task_pool.rs"]
mod tests;
