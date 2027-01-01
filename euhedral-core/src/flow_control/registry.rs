use super::identity::IdentityAllocator;
use super::registry_owner::RegistryOwner;
use super::registry_workers::{Worker, WorkerRoster, worker_index};
use super::upstream_handoff::UpstreamHandoff;
use super::upstream_queue::{Entry, UpstreamHandle, UpstreamQueue};
use super::views::Views;
use super::wake::{WakeEpoch, WakeHandles, drain_step, publish_snapshot};
use euhedral_data_structures::atomics::{CachePadded, PaddedAtomicLong};
use euhedral_data_structures::queues::{Multi, Producer};
use euhedral_data_structures::sync::LifecycleMutex;
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::topology::Topology;
use euhedral_hardware_utils::util::CpuSet;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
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
struct WorkerData {
    cpu: Option<usize>,
    thread: Thread,
}

struct RegisteredHandle(Arc<dyn UpstreamHandle>);

struct State {
    workers: WorkerRoster<WorkerData, Entry>,
    /// Handles added so far, so a worker registering later starts with all of them.
    handles: Vec<Arc<RegisteredHandle>>,
    compacting: bool,
    registering: BTreeSet<u64>,
    /// Length of `handles` at which `add_handle` compacts completed entries.
    next_compact_len: usize,
}

impl Default for State {
    fn default() -> Self {
        Self {
            workers: WorkerRoster::new(),
            handles: Vec::new(),
            compacting: false,
            registering: BTreeSet::new(),
            next_compact_len: MIN_COMPACT_HANDLES,
        }
    }
}

/// Clears the in-flight flag even if a handle callback unwinds.
struct Compaction<'a>(&'a LifecycleMutex<State>);

impl Drop for Compaction<'_> {
    fn drop(&mut self) {
        self.0.lock().compacting = false;
    }
}

/// Prevents a same-queue registration from reentering its seed callbacks.
struct Registration<'a> {
    state: &'a LifecycleMutex<State>,
    queue_id: u64,
}

impl Drop for Registration<'_> {
    fn drop(&mut self) {
        self.state.lock().registering.remove(&self.queue_id);
    }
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
    owner: RegistryOwner<Arc<Views>>,
    upstream_count: Arc<PaddedAtomicLong>,
    thread_count: AtomicUsize,
    /// One past each CPU's rank among the workers' CPUs, or zero for a CPU without workers.
    ranks: Box<[AtomicUsize]>,
    p_cpus: CpuSet,
    shuffle_window: usize,
    state: LifecycleMutex<State>,
    wake_epoch: CachePadded<WakeEpoch>,
    wake_handles: CachePadded<WakeHandles<Box<[Thread]>>>,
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
            owner: RegistryOwner::new(NEXT_ID.allocate(), Arc::new(Views::new())),
            upstream_count: Arc::new(PaddedAtomicLong::new(0)),
            thread_count: AtomicUsize::new(0),
            ranks: (0..cpu_span).map(|_| AtomicUsize::new(0)).collect(),
            p_cpus,
            shuffle_window: cpu_span.max(1),
            state: LifecycleMutex::new(State::default()),
            wake_epoch: CachePadded::new(WakeEpoch::new()),
            wake_handles: CachePadded::new(WakeHandles::new(Box::default())),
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
        self.owner.id()
    }

    pub(super) fn views(&self) -> &Arc<Views> {
        self.owner.views()
    }

    /// Makes the calling thread a worker. Does nothing if it already is one.
    pub fn register(self: &Arc<Self>) {
        self.register_with(affinity::current_cpu);
    }

    /// Like [`register`](Self::register), taking the thread's CPU from `cpu` if its queue is new.
    pub(crate) fn register_with(self: &Arc<Self>, cpu: impl FnOnce() -> Option<usize>) {
        let worker = self.thread_queue(cpu, |queue| Worker {
            queue_id: queue.queue_id,
            producer: queue.producer.clone(),
            data: WorkerData {
                cpu: queue.cpu,
                thread: thread::current(),
            },
        });
        let Some(worker) = worker else {
            return;
        };
        // A worker reads the lattice's cells from a view of its own.
        self.register_reader();
        let queue_id = worker.queue_id;
        {
            let mut state = self.state.lock();
            if worker_index(state.workers.as_slice(), queue_id).is_some()
                || !state.registering.insert(queue_id)
            {
                return;
            }
        }
        let _registration = Registration {
            state: &self.state,
            queue_id,
        };
        self.compact_handles(true);
        let prepared = RefCell::new(BTreeMap::<_, (Arc<RegisteredHandle>, Option<Entry>)>::new());
        loop {
            let mut guard = self.state.lock();
            let state = &mut *guard;
            if !state.registering.contains(&queue_id) {
                return;
            }
            let missing: Vec<_> = state
                .handles
                .iter()
                .filter(|handle| !prepared.borrow().contains_key(&Arc::as_ptr(handle)))
                .cloned()
                .collect();
            if missing.is_empty() {
                let seeds: Vec<_> = state
                    .handles
                    .iter()
                    .filter(|handle| prepared.borrow()[&Arc::as_ptr(handle)].1.is_some())
                    .collect();
                state.workers.register_seeded(worker, &seeds, |handle| {
                    prepared
                        .borrow_mut()
                        .remove(&Arc::as_ptr(handle))
                        .unwrap()
                        .1
                        .unwrap()
                });
                self.thread_count.fetch_add(1, Ordering::Relaxed);
                self.rank_cpus(state);
                self.publish_worker_threads(state);
                drop(guard);
                break;
            }
            drop(guard);
            for handle in missing {
                let entry = (!handle.0.is_complete()).then(|| Entry::new(handle.0.clone()));
                prepared
                    .borrow_mut()
                    .insert(Arc::as_ptr(&handle), (handle, entry));
            }
        }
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
                    .partition(|queue| queue.registry_id == self.id());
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
                    .find(|queue| queue.registry_id == self.id())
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

    /// Counter incremented by every [`wake_workers`](Self::wake_workers) call.
    /// It stays monotonic within the per-registry limit of `u64::MAX` wake calls.
    ///
    /// Thread safe and lock-free.
    pub fn wake_epoch(&self) -> u64 {
        self.wake_epoch.load()
    }

    /// Increments [`wake_epoch`](Self::wake_epoch) and unparks every registered worker thread
    /// other than the calling thread.
    ///
    /// A registry supports up to `u64::MAX` calls to this method.
    ///
    /// Thread safe and lock-free on every thread, including unregistered external threads and
    /// lattice workers inside a hot scope or nested view read.
    pub fn wake_workers(&self) {
        self.drain_wakes_from(true);
    }

    /// Drains any pending worker-thread snapshot and serves any unserved wake epoch using
    /// `SeqCst` Dekker pairing with [`ClaimCell`] and [`Mailbox`].
    fn drain_wakes(&self) {
        self.drain_wakes_from(false);
    }

    fn drain_wakes_from(&self, mut publish_epoch: bool) {
        let current = thread::current().id();
        while !drain_step(
            &self.wake_handles.threads,
            &self.wake_handles.pending,
            &self.wake_epoch,
            publish_epoch,
            |threads| {
                for worker in threads.iter() {
                    if worker.id() != current {
                        worker.unpark();
                    }
                }
            },
        ) {
            publish_epoch = false;
        }
    }

    /// Adds `handle`: every worker's queue receives it, and it counts as live until
    /// [`remove_handle`](Self::remove_handle) reports it complete.
    pub fn add_handle(&self, handle: Arc<dyn UpstreamHandle>) {
        self.publish_handle(handle, true);
    }

    pub(super) fn count_handle(&self) {
        self.upstream_count.increment_and_get();
    }

    pub(super) fn publish_counted_handle(&self, handle: Arc<dyn UpstreamHandle>) {
        self.publish_handle(handle, false);
    }

    fn publish_handle(&self, handle: Arc<dyn UpstreamHandle>, count_on_publish: bool) {
        self.compact_handles(false);
        let prepared = RefCell::new(BTreeMap::new());
        loop {
            let mut state = self.state.lock();
            let missing: Vec<_> = state
                .workers
                .as_slice()
                .iter()
                .map(|worker| worker.queue_id)
                .filter(|queue_id| !prepared.borrow().contains_key(queue_id))
                .collect();
            if missing.is_empty() {
                if count_on_publish {
                    self.count_handle();
                }
                state
                    .workers
                    .publish_all(|queue_id| prepared.borrow_mut().remove(&queue_id).unwrap());
                state.handles.push(Arc::new(RegisteredHandle(handle)));
                drop(state);
                break;
            }
            drop(state);
            for queue_id in missing {
                let entry = Entry::new(handle.clone());
                prepared.borrow_mut().insert(queue_id, entry);
            }
        }
        log::trace!("added an upstream handle");
    }

    fn compact_handles(&self, force: bool) {
        let snapshot = {
            let mut state = self.state.lock();
            if state.compacting || (!force && state.handles.len() < state.next_compact_len) {
                return;
            }
            let snapshot = state.handles.clone();
            state.compacting = true;
            snapshot
        };
        let compaction = Compaction(&self.state);
        let mut complete = snapshot
            .iter()
            .map(|handle| handle.0.is_complete())
            .collect::<Vec<_>>()
            .into_iter();
        let removed = {
            let mut state = self.state.lock();
            let removed = state
                .handles
                .extract_if(..snapshot.len(), |_| complete.next().unwrap())
                .collect::<Vec<_>>();
            state.next_compact_len = state
                .handles
                .len()
                .saturating_mul(2)
                .max(MIN_COMPACT_HANDLES);
            removed
        };
        drop(removed);
        drop(snapshot);
        drop(compaction);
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
                let index = match queues
                    .iter()
                    .position(|queue| queue.registry_id == self.id())
                {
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
        let (producer, handoff) = UpstreamHandoff::new(HANDLE_QUEUE_CHUNK, pooled_chunks);
        let queue = UpstreamQueue::new(
            cpu,
            handoff,
            self.upstream_count.clone(),
            self.shuffle_window,
        );
        ThreadQueue {
            registry: Arc::downgrade(self),
            registry_id: self.id(),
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
            state.registering.remove(&queue_id);
            if state.workers.withdraw(queue_id).is_none() {
                return;
            }
            self.thread_count.fetch_sub(1, Ordering::Relaxed);
            self.rank_cpus(&state);
            self.publish_worker_threads(&state);
            !state.workers.as_slice().is_empty()
        };
        if has_remaining {
            // Wake remaining workers so a newly promoted rank-1 primary worker exits ExternalWake.
            self.wake_workers();
        } else {
            // Drain the empty snapshot through the Dekker path so the departing Thread handle is
            // dropped promptly without swallowing any concurrent wake_workers() call.
            self.drain_wakes();
        }
        log::trace!("removed a worker thread");
    }

    /// Publishes the registered worker thread handles to `self.wake_handles.pending`.
    /// Called while holding `self.state` so snapshots cannot publish out of order.
    fn publish_worker_threads(&self, state: &State) {
        let threads: Box<[Thread]> = state
            .workers
            .as_slice()
            .iter()
            .map(|worker| worker.data.thread.clone())
            .collect();
        publish_snapshot(&self.wake_handles.pending, threads);
    }

    fn rank_cpus(&self, state: &State) {
        let cpus: BTreeSet<usize> = state
            .workers
            .as_slice()
            .iter()
            .filter_map(|worker| worker.data.cpu)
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

#[cfg(test)]
#[path = "../../tests/unit/flow_control/registry.rs"]
mod tests;
