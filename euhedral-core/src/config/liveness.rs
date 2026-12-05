use euhedral_data_structures::sync::LifecycleMutex;
use euhedral_hardware_utils::util::CpuSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, Thread};
use std::time::{Duration, Instant};

/// The longest single wait while [`CloneLivenessRegistry::await_termination`] polls a worker.
const POLL: Duration = Duration::from_micros(5);

/// Publishes which worker threads are running for one clone and its optional SMT buddy, one slot per
/// participating logical CPU.
#[derive(Debug)]
pub struct CloneLivenessRegistry {
    cpus: CpuSet,
    /// Indexed by logical CPU id; `None` for ids outside `cpus`.
    slots: Box<[Option<WorkerSlot>]>,
}

impl CloneLivenessRegistry {
    /// Creates a registry with one publication slot for each CPU in `effective_cpus`.
    pub fn new(effective_cpus: &CpuSet) -> Self {
        let mut slots: Vec<Option<WorkerSlot>> = (0..effective_cpus.span()).map(|_| None).collect();
        for cpu in effective_cpus.iter() {
            slots[cpu] = Some(WorkerSlot::default());
        }
        Self {
            cpus: effective_cpus.clone(),
            slots: slots.into(),
        }
    }

    /// The CPUs this registry has slots for.
    pub fn cpus(&self) -> &CpuSet {
        &self.cpus
    }

    /// The publication slot of one participating logical CPU.
    pub fn slot(&self, cpu: usize) -> Option<&WorkerSlot> {
        self.slots.get(cpu).and_then(Option::as_ref)
    }

    /// A consistent snapshot of every participating worker, in CPU order.
    pub fn workers(&self) -> Vec<Worker> {
        self.participants().map(WorkerSlot::snapshot).collect()
    }

    /// Waits until every participating worker has stopped running. False if `deadline` passes
    /// first.
    pub fn await_termination(&self, deadline: Instant) -> bool {
        for slot in self.participants() {
            while slot.running() {
                let now = Instant::now();
                if now >= deadline {
                    return false;
                }
                #[allow(clippy::disallowed_methods, reason = "LIFECYCLE(C29)")]
                thread::sleep(POLL.min(deadline - now));
            }
        }
        true
    }

    fn participants(&self) -> impl Iterator<Item = &WorkerSlot> {
        self.slots.iter().flatten()
    }
}

/// A worker as seen at one instant: its thread while it runs, and whether it runs.
#[derive(Clone, Debug)]
pub struct Worker {
    pub thread: Option<Thread>,
    pub running: bool,
}

/// Where one worker publishes its entry and exit.
#[derive(Debug, Default)]
pub struct WorkerSlot {
    thread: LifecycleMutex<Option<Thread>>,
    running: AtomicBool,
}

impl WorkerSlot {
    /// The running worker's thread.
    pub fn thread(&self) -> Option<Thread> {
        self.lock().clone()
    }

    /// Returns `true` (`Acquire` load) while a worker thread is published as running in this slot.
    pub fn running(&self) -> bool {
        self.running.load(Ordering::Acquire)
    }

    /// Publishes `worker` as running.
    pub fn enter(&self, worker: Thread) {
        let mut thread = self.lock();
        *thread = Some(worker);
        self.running.store(true, Ordering::Release);
    }

    /// Publishes that the worker has stopped.
    pub fn exit(&self) {
        let mut thread = self.lock();
        *thread = None;
        self.running.store(false, Ordering::Release);
    }

    fn snapshot(&self) -> Worker {
        let thread = self.lock();
        Worker {
            running: thread.is_some(),
            thread: thread.clone(),
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Option<Thread>> {
        self.thread.lock()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/config/liveness/tests.rs"]
mod tests;
