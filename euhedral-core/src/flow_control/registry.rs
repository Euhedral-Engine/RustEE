use super::identity::IdentityAllocator;
use super::upstream_queue::{Entry, UpstreamHandle, UpstreamQueue};
use super::views::Views;
use euhedral_data_structures::atomics::{CachePadded, PaddedAtomicLong};
use euhedral_data_structures::queues::{MpscQueue, Multi, Producer};
use euhedral_data_structures::sync::{ClaimCell, LifecycleMutex, Mailbox};
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::topology::Topology;
use euhedral_hardware_utils::util::CpuSet;
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use std::thread::{self, Thread};

/// Chunk size of each worker's handle queue.
const HANDLE_QUEUE_CHUNK: usize = 256;
/// Minimum handle-list length before `add_handle` compacts completed handles.
const MIN_COMPACT_HANDLES: usize = 64;

static NEXT_ID: IdentityAllocator = IdentityAllocator::new();

thread_local! {
    static THREAD_QUEUES: RefCell<Vec<ThreadQueue>> = const { RefCell::new(Vec::new()) };
}

/// Thread-bound handle to the calling worker's [`UpstreamQueue`] for one [`UpstreamRegistry`],
/// resolved once at worker startup so hot cycles avoid per-call TLS and registry-list scans while
/// remaining re-entrancy safe via `RefCell::try_borrow_mut`.
///
/// Not `Send` or `Sync`: stays on the worker thread that obtained it.
pub struct ThreadQueueHandle {
    queue: Rc<RefCell<UpstreamQueue>>,
}

impl ThreadQueueHandle {
    /// Runs `f` with the worker's queue, returning `None` if already borrowed further up the stack.
    #[inline]
    pub fn with<R>(&self, f: impl FnOnce(&mut UpstreamQueue) -> R) -> Option<R> {
        let mut queue = self.queue.try_borrow_mut().ok()?;
        Some(f(&mut queue))
    }
}

/// This thread's queue for one registry. Dropping it, when the thread exits or
/// [`UpstreamRegistry::remove_thread`] runs, withdraws the thread from the registry.
struct ThreadQueue {
    registry: Weak<UpstreamRegistry>,
    registry_id: u64,
    queue_id: u64,
    cpu: Option<usize>,
    queue: Rc<RefCell<UpstreamQueue>>,
    producer: Producer<Entry, Multi>,
    /// The (core, socket) the worker runs on, if it said (see [`UpstreamRegistry::set_worker_location`]).
    location: Cell<Option<(usize, usize)>>,
}

impl Drop for ThreadQueue {
    fn drop(&mut self) {
        if let Some(registry) = self.registry.upgrade() {
            registry.unregister(self.queue_id);
        }
    }
}

/// A registered worker: where new handles are sent for it.
struct Worker {
    queue_id: u64,
    cpu: Option<usize>,
    producer: Producer<Entry, Multi>,
    thread: Thread,
}

struct State {
    workers: Vec<Worker>,
    /// Handles added so far, so a worker registering later starts with all of them.
    handles: Vec<Arc<dyn UpstreamHandle>>,
    /// Length of `handles` at which `add_handle` compacts completed entries.
    next_compact_len: usize,
}

impl Default for State {
    fn default() -> Self {
        Self {
            workers: Vec::new(),
            handles: Vec::new(),
            next_compact_len: MIN_COMPACT_HANDLES,
        }
    }
}

impl State {
    fn compact_handles(&mut self) {
        self.handles.retain(|handle| !handle.is_complete());
        self.next_compact_len = self
            .handles
            .len()
            .saturating_mul(2)
            .max(MIN_COMPACT_HANDLES);
    }
}

/// Snapshot of registered worker threads and the latest wake epoch already served for them.
#[derive(Default)]
struct WakeState {
    threads: Box<[Thread]>,
    served_epoch: u64,
}

/// Lock-free wake hand-off state isolated on its own cache line from read-mostly registry fields.
#[derive(Default)]
struct WakeHandles {
    threads: ClaimCell<WakeState>,
    pending: Mailbox<Box<[Thread]>>,
}

/// The upstream handles feeding one lattice, and the workers servicing them.
///
/// Every thread that pulls or requests through the lattice has its own [`UpstreamQueue`]. A
/// thread that [registers](Self::register) is a worker: its queue receives every handle, those
/// added before it registered included. The queue of a thread that never registers stays empty.
///
/// The edges of one lattice share its registry.
///
/// The registry also owns the lattice's cells (see [`Cell`](super::views::Cell)): the values its workers read on every
/// frame and that change only when the lattice is rebuilt. They reach the workers through queues.
pub struct UpstreamRegistry {
    id: u64,
    views: Arc<Views>,
    upstream_count: Arc<PaddedAtomicLong>,
    thread_count: AtomicUsize,
    /// One past each CPU's rank among the workers' CPUs, or zero for a CPU without workers.
    ranks: Box<[AtomicUsize]>,
    p_cpus: CpuSet,
    shuffle_window: usize,
    state: LifecycleMutex<State>,
    wake_epoch: CachePadded<AtomicU64>,
    wake_handles: CachePadded<WakeHandles>,
}

impl UpstreamRegistry {
    /// A registry ranking workers by this machine's topology.
    pub fn new() -> Arc<Self> {
        let topology = Topology::system();
        Self::with_topology(topology.cpu_span(), topology.p_cpu_set().clone())
    }

    /// A registry for CPU ids below `cpu_span`, ranking the CPUs in `p_cpus` first.
    pub fn with_topology(cpu_span: usize, p_cpus: CpuSet) -> Arc<Self> {
        Arc::new(Self {
            id: NEXT_ID.allocate(),
            views: Arc::new(Views::new()),
            upstream_count: Arc::new(PaddedAtomicLong::new(0)),
            thread_count: AtomicUsize::new(0),
            ranks: (0..cpu_span).map(|_| AtomicUsize::new(0)).collect(),
            p_cpus,
            shuffle_window: cpu_span.max(1),
            state: LifecycleMutex::new(State::default()),
            wake_epoch: CachePadded::new(AtomicU64::new(0)),
            wake_handles: CachePadded::new(WakeHandles::default()),
        })
    }

    /// Runs `f` with the calling thread's queue, creating the queue on first use.
    ///
    /// Returns `None` when the queue is already in use further up this thread's stack, as when a
    /// source pulled by the queue calls back into the lattice, or while the thread is exiting.
    pub fn with_thread_queue<R>(
        self: &Arc<Self>,
        f: impl FnOnce(&mut UpstreamQueue) -> R,
    ) -> Option<R> {
        let queue = self.thread_queue(affinity::current_cpu, |queue| queue.queue.clone())?;
        let mut queue = queue.try_borrow_mut().ok()?;
        Some(f(&mut queue))
    }

    /// Resolves and returns a thread-bound handle to the calling thread's [`UpstreamQueue`],
    /// creating the queue on first use. Returns `None` while the thread is exiting.
    pub fn thread_queue_handle(self: &Arc<Self>) -> Option<ThreadQueueHandle> {
        self.thread_queue(affinity::current_cpu, |queue| ThreadQueueHandle {
            queue: queue.queue.clone(),
        })
    }

    pub(super) fn id(&self) -> u64 {
        self.id
    }

    pub(super) fn views(&self) -> &Arc<Views> {
        &self.views
    }

    /// Makes the calling thread a worker. Does nothing if it already is one.
    pub fn register(self: &Arc<Self>) {
        self.register_with(affinity::current_cpu);
    }

    /// Like [`register`](Self::register), taking the thread's CPU from `cpu` if its queue is new.
    pub(crate) fn register_with(self: &Arc<Self>, cpu: impl FnOnce() -> Option<usize>) {
        let worker = self.thread_queue(cpu, |queue| Worker {
            queue_id: queue.queue_id,
            cpu: queue.cpu,
            producer: queue.producer.clone(),
            thread: thread::current(),
        });
        let Some(worker) = worker else {
            return;
        };
        // A worker reads the lattice's cells from a view of its own.
        self.register_reader();
        let mut state = self.state.lock();
        if state
            .workers
            .iter()
            .any(|known| known.queue_id == worker.queue_id)
        {
            return;
        }
        state.compact_handles();
        for handle in &state.handles {
            offer(&worker.producer, handle);
        }
        state.workers.push(worker);
        self.thread_count.fetch_add(1, Ordering::Relaxed);
        self.rank_cpus(&state);
        self.publish_worker_threads(&state);
        log::trace!("registered a worker thread");
    }

    /// Drops the calling thread's queue and withdraws the thread as a worker. The thread gets a new,
    /// empty queue if it uses the lattice again.
    pub fn remove_thread(&self) {
        let removed: Vec<ThreadQueue> = THREAD_QUEUES
            .try_with(|queues| {
                let mut queues = queues.borrow_mut();
                let (removed, kept) = queues
                    .drain(..)
                    .partition(|queue| queue.registry_id == self.id);
                *queues = kept;
                removed
            })
            .unwrap_or_default();
        drop(removed);
        self.remove_reader();
    }

    /// Records the (core, socket) the calling worker runs on, for the pull that reads it while its queue is in use (a
    /// placement policy's wrapper asks where it is running). Call it after [`register`](Self::register).
    pub fn set_worker_location(self: &Arc<Self>, core: usize, socket: usize) {
        let _ = self.thread_queue(|| None, |queue| queue.location.set(Some((core, socket))));
    }

    /// The (core, socket) the calling thread said it runs on, if it did. Reads the thread's record without taking its
    /// queue, so it works from inside a pull.
    pub fn worker_location(&self) -> Option<(usize, usize)> {
        THREAD_QUEUES
            .try_with(|queues| {
                queues
                    .borrow()
                    .iter()
                    .find(|queue| queue.registry_id == self.id)
                    .and_then(|queue| queue.location.get())
            })
            .ok()
            .flatten()
    }

    /// The number of live upstream handles.
    pub fn upstream_handle_count(&self) -> u64 {
        self.upstream_count.get_opaque().max(0) as u64
    }

    /// The number of registered worker threads.
    pub fn thread_count(&self) -> usize {
        self.thread_count.load(Ordering::Relaxed)
    }

    /// `cpu`'s rank among the CPUs of the workers, starting from 1: performance CPUs first, then the
    /// rest, each in id order. `None` for a CPU without workers.
    pub fn thread_rank(&self, cpu: usize) -> Option<usize> {
        let rank = self.ranks.get(cpu)?.load(Ordering::Acquire);
        (rank != 0).then_some(rank)
    }

    /// Monotonic counter incremented by every [`wake_workers`](Self::wake_workers) call.
    ///
    /// Thread safe and lock-free.
    pub fn wake_epoch(&self) -> u64 {
        self.wake_epoch.load(Ordering::SeqCst)
    }

    /// Increments [`wake_epoch`](Self::wake_epoch) and unparks every registered worker thread
    /// other than the calling thread.
    ///
    /// Thread safe and lock-free on every thread, including unregistered external threads and
    /// lattice workers inside a hot scope or nested view read.
    pub fn wake_workers(&self) {
        self.wake_epoch.fetch_add(1, Ordering::SeqCst);
        self.drain_wakes();
    }

    /// Drains any pending worker-thread snapshot and serves any unserved wake epoch using
    /// `SeqCst` Dekker pairing with [`ClaimCell`] and [`Mailbox`].
    fn drain_wakes(&self) {
        let current = thread::current().id();
        loop {
            let Some(mut state) = self.wake_handles.threads.try_claim() else {
                return;
            };
            let updated = if let Some(latest) = self.wake_handles.pending.take() {
                state.threads = latest;
                true
            } else {
                false
            };
            let epoch = self.wake_epoch.load(Ordering::SeqCst);
            if epoch != state.served_epoch || (updated && epoch != 0) {
                state.served_epoch = epoch;
                for worker in state.threads.iter() {
                    if worker.id() != current {
                        worker.unpark();
                    }
                }
            }
            let served = state.served_epoch;
            state.release_seq_cst();
            if self.wake_epoch.load(Ordering::SeqCst) == served
                && self.wake_handles.pending.is_empty_seq_cst()
            {
                return;
            }
        }
    }

    /// Adds `handle`: every worker's queue receives it, and it counts as live until
    /// [`remove_handle`](Self::remove_handle) reports it complete.
    pub fn add_handle(&self, handle: Arc<dyn UpstreamHandle>) {
        let mut state = self.state.lock();
        if state.handles.len() >= state.next_compact_len {
            state.compact_handles();
        }
        for worker in &state.workers {
            offer(&worker.producer, &handle);
        }
        state.handles.push(handle);
        self.upstream_count.increment_and_get();
        log::trace!("added an upstream handle");
    }

    /// Stops counting a handle that completed; a handle reports its completion here exactly once.
    /// Queues drop the handle when they next come across it.
    pub fn remove_handle(&self) {
        self.upstream_count.decrement_and_get();
    }

    /// Runs `f` with the calling thread's queue, creating the queue on first use.
    fn thread_queue<R>(
        self: &Arc<Self>,
        cpu: impl FnOnce() -> Option<usize>,
        f: impl FnOnce(&ThreadQueue) -> R,
    ) -> Option<R> {
        THREAD_QUEUES
            .try_with(|queues| {
                let mut queues = queues.borrow_mut();
                let index = match queues.iter().position(|queue| queue.registry_id == self.id) {
                    Some(index) => index,
                    None => {
                        queues.retain(|queue| queue.registry.strong_count() > 0);
                        queues.push(self.new_thread_queue(cpu()));
                        queues.len() - 1
                    }
                };
                f(&queues[index])
            })
            .ok()
    }

    fn new_thread_queue(self: &Arc<Self>, cpu: Option<usize>) -> ThreadQueue {
        // A full shuffle can hold another pending pull and the current entry.
        // Allow for a partially used chunk at the edge of the batch.
        let pooled_chunks = (self.shuffle_window + 2).div_ceil(HANDLE_QUEUE_CHUNK - 1) + 1;
        let (_, producer, consumer) =
            MpscQueue::with_pool_and_handles(HANDLE_QUEUE_CHUNK, pooled_chunks);
        let queue = UpstreamQueue::new(
            cpu,
            consumer,
            producer.clone(),
            self.upstream_count.clone(),
            self.shuffle_window,
        );
        ThreadQueue {
            registry: Arc::downgrade(self),
            registry_id: self.id,
            queue_id: NEXT_ID.allocate(),
            cpu,
            queue: Rc::new(RefCell::new(queue)),
            producer,
            location: Cell::new(None),
        }
    }

    fn unregister(&self, queue_id: u64) {
        let has_remaining = {
            let mut state = self.state.lock();
            let Some(index) = state
                .workers
                .iter()
                .position(|worker| worker.queue_id == queue_id)
            else {
                return;
            };
            state.workers.swap_remove(index);
            self.thread_count.fetch_sub(1, Ordering::Relaxed);
            self.rank_cpus(&state);
            self.publish_worker_threads(&state);
            log::trace!("removed a worker thread");
            !state.workers.is_empty()
        };
        if has_remaining {
            // Wake remaining workers so a newly promoted rank-1 primary worker exits ExternalWake.
            self.wake_workers();
        } else {
            // Drain the empty snapshot through the Dekker path so the departing Thread handle is
            // dropped promptly without swallowing any concurrent wake_workers() call.
            self.drain_wakes();
        }
    }

    /// Publishes the registered worker thread handles to `self.wake_handles.pending`.
    /// Called while holding `self.state` so snapshots cannot publish out of order.
    fn publish_worker_threads(&self, state: &State) {
        let threads: Box<[Thread]> = state
            .workers
            .iter()
            .map(|worker| worker.thread.clone())
            .collect();
        self.wake_handles.pending.replace_seq_cst(threads);
    }

    fn rank_cpus(&self, state: &State) {
        let cpus: BTreeSet<usize> = state
            .workers
            .iter()
            .filter_map(|worker| worker.cpu)
            .filter(|&cpu| cpu < self.ranks.len())
            .collect();
        let mut ranks = vec![0; self.ranks.len()];
        let performance = cpus.iter().filter(|&&cpu| self.p_cpus.contains(cpu));
        let efficiency = cpus.iter().filter(|&&cpu| !self.p_cpus.contains(cpu));
        for (rank, &cpu) in performance.chain(efficiency).enumerate() {
            ranks[cpu] = rank + 1;
        }
        for (slot, rank) in self.ranks.iter().zip(ranks) {
            slot.store(rank, Ordering::Release);
        }
    }
}

fn offer(producer: &Producer<Entry, Multi>, handle: &Arc<dyn UpstreamHandle>) {
    if producer.offer(Entry::new(handle.clone())).is_err() {
        unreachable!("upstream handle queues are unbounded");
    }
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/registry.rs"]
mod tests;
