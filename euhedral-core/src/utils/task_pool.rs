//! Fixed-size pool of named worker threads with lock-free submission and dispatch.

#[path = "task_pool/protocol.rs"]
mod protocol;

use super::{contain_unwind, discard_panic_payload};

#[cfg(test)]
use euhedral_data_structures::queues::{Consumer, Single};
#[cfg(test)]
use euhedral_data_structures::sync::ClaimGuard;
#[cfg(test)]
use protocol::PollOutcome;
use protocol::{WorkerSlot, worker_count};
use std::fmt;
use std::panic::{self, AssertUnwindSafe};
#[cfg(test)]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread::{self, Thread};

type Shared = protocol::Shared<Task, OnceLock<Thread>>;

/// A heap-allocated one-shot closure run by a [`TaskPool`].
pub type Task = Box<dyn FnOnce() + Send>;

fn notify(thread: &OnceLock<Thread>) {
    if let Some(thread) = thread.get() {
        thread.unpark();
    }
}

/// A fixed set of named threads running submitted tasks lock-free on the submission and dispatch
/// paths.
///
/// Thread safe. A worker attempts to log an unwinding task panic and continues running even
/// if the logger unwinds. [`shutdown`](Self::shutdown) stops taking new tasks and lets every
/// queued task finish.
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
        let count = worker_count(threads);
        let workers = (0..count)
            .map(|_| WorkerSlot::new(OnceLock::new()))
            .collect();
        let shared = Arc::new(Shared::new(workers));
        let valid = !name.contains('\0');
        if !valid {
            contain_unwind(|| {
                log::error!("could not start task pool: thread name contains NUL byte")
            });
        }
        shared.start(valid, |index| {
            let worker_shared = Arc::clone(&shared);
            match thread::Builder::new()
                .name(name.to_string())
                .spawn(move || work(&worker_shared, index))
            {
                Ok(handle) => {
                    let _ = shared.workers[index].thread.set(handle.thread().clone());
                    true
                }
                Err(error) => {
                    contain_unwind(|| log::error!("could not start a {name} thread: {error}"));
                    false
                }
            }
        });
        Self { shared }
    }

    /// Queues `task`, or hands it back untouched once the pool is shut down.
    pub fn execute(&self, task: impl FnOnce() + Send + 'static) -> Result<(), Task> {
        self.shared.submit(|| Box::new(task), notify)
    }

    /// Runs `task` on the pool, or on the calling thread once the pool is shut down.
    pub fn execute_or_run(&self, task: impl FnOnce() + Send + 'static) {
        protocol::execute_or_run(|| self.execute(task));
    }

    /// Stops taking tasks; every already-queued or in-flight task still runs.
    pub fn shutdown(&self) {
        self.shared.shutdown(notify);
    }
}

impl fmt::Debug for TaskPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TaskPool")
            .field("workers", &self.shared.workers.len())
            .field("closed", &self.shared.closed())
            .finish()
    }
}

impl Drop for TaskPool {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn run_task(task: Task) {
    if let Err(payload) = panic::catch_unwind(AssertUnwindSafe(task)) {
        discard_panic_payload(payload);
        contain_unwind(|| log::error!("a pooled task panicked"));
    }
}

#[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
fn park_worker() {
    thread::park();
}

fn work(shared: &Shared, index: usize) {
    let slot = &shared.workers[index];
    let _ = slot.thread.set(thread::current());
    loop {
        let claim = shared.claim(slot, park_worker);
        if shared.step(slot, claim, notify, run_task, park_worker) {
            break;
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/utils/task_pool.rs"]
mod tests;
