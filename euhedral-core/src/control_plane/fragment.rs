use super::cache::{CacheDirectory, ControlPlaneCache};
use super::decision_tree::{BodyCost, BodyCostView, DecisionTree, ExecutionPath};
use crate::config::{CloneConfig, CloneLivenessRegistry, DeepIdlePolicy, FragmentConfig};
use crate::flow_control::{
    LatticeEdge, LatticeHotSource, ThreadQueueHandle, UpstreamQueue, UpstreamRegistry, ViewHandle,
};
use crate::generics::{CloneableObject, LatticeSource};
use crate::metrics::{
    ExecutionMetrics, FlowStats, Meter, MeterSource, MetricsRegistry, ServiceTimeSink,
};
use crate::utils::{FlowContext, FlowRecorder};
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::sync::{HotScope, LifecycleMutex};
use euhedral_hardware_utils::affinity::{self, ExecutorError, PinnedThreadExecutor, TaskInterrupt};
use euhedral_hardware_utils::monitor::CoreSnapshot;
use std::error::Error;
use std::fmt;
use std::panic::{self, AssertUnwindSafe};
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, MutexGuard, Weak};
use std::thread::{self, Thread};
use std::time::{Duration, Instant};

/// Converts a rate per nanosecond to one per second.
const NANOS_PER_SECOND: f64 = 1_000_000_000.0;
/// How long building a fragment waits for the CPU's previous executor, closed but with workers still winding down.
const EXECUTOR_WAIT: Duration = Duration::from_secs(5);

/// How long a worker with neither upstreams nor cached frames parks.
const EMPTY_PARK: Duration = Duration::from_micros(15);
/// The last snapshot timestamp before any snapshot is followed: older than any real one.
const NO_SNAPSHOT: i64 = i64::MIN;
/// How often [`ControlPlaneFragment::reset`] checks on the worker.
const RESET_POLL: Duration = Duration::from_micros(5);

/// Why a fragment could not be built.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FragmentError {
    /// The clone config was not built by a lattice's shard, so it names no cache directory.
    NoCacheDirectory,
    /// The clone config has no effective CPU.
    NoCpu,
    /// The lattice's topology does not know the CPU.
    UnknownCpu(usize),
    /// The CPU's pinned executor could not be had.
    Executor(ExecutorError),
}

impl fmt::Display for FragmentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoCacheDirectory => f.write_str("the clone config names no cache directory"),
            Self::NoCpu => f.write_str("the clone config has no effective CPU"),
            Self::UnknownCpu(cpu) => write!(f, "CPU {cpu} is not in the lattice's topology"),
            Self::Executor(error) => write!(f, "no pinned executor: {error}"),
        }
    }
}

impl Error for FragmentError {}

/// The worker that runs one core's frames: it owns a thread pinned to one CPU of the core, which
/// takes frames from the core's [`ControlPlaneCache`] and the worker's upstreams and pushes them
/// out through [`output`](CloneableObject::output).
///
/// Each cycle the worker runs cached frames first, then picks a path with its policy: run frames
/// straight from upstream, stage them in the cache by requesting a batch, or sit the cycle out.
/// When that finds nothing it steals from the next cache of the lattice, and failing that it parks.
/// With a max batch of [`FragmentConfig::POLL_MODE_MAX_BATCH`] or less the worker polls its cache
/// and the caches it steals from instead of taking from them greedily, so a frame that blocks holds up nothing
/// another worker could run ([`ControlPlaneCache::poll`]).
/// Batches grow and shrink with the frames' service time, within a cap that falls as the CPU's
/// pressure rises.
///
/// With SMT enabled and two effective CPUs, the fragment runs a second worker, its SMT buddy, on
/// the core's second CPU. The core's frames reach this fragment's cache, which steers
/// [`CacheLocal`](crate::flow_control::RoutingPolicy::CacheLocal) frames whose origin CPU matches
/// either sibling directly to that sibling's cache, and hands remaining frames with an odd routing
/// hash to the buddy's. The buddy follows this fragment through its lifecycle and has
/// its own [`output`](CloneableObject::output).
///
/// Build fragments by cloning a [`FragmentConfig`] onto a core.
pub struct ControlPlaneFragment {
    name: String,
    core: usize,
    cpu: usize,
    socket: usize,
    p_core: bool,
    config: FragmentConfig,
    deep_idle: DeepIdlePolicy,
    liveness: Arc<CloneLivenessRegistry>,
    registry: Arc<UpstreamRegistry>,
    cache: Arc<ControlPlaneCache>,
    output: Arc<LatticeHotSource>,
    /// The body-cost estimate as the worker last published it; the worker owns the estimate itself.
    body_cost: Arc<BodyCostView>,
    /// This fragment's use of its CPU's executor, which other fragments on the CPU share. Closing
    /// the fragment releases the use; the executor closes with its last one.
    executor: PinnedThreadExecutor,
    /// Interrupts this fragment's worker task alone; set while a worker has been submitted.
    task: LifecycleMutex<Option<TaskInterrupt>>,
    buddy: Option<Arc<ControlPlaneFragment>>,
    /// Serializes start, reset and close.
    lifecycle: LifecycleMutex<()>,
    /// The timestamp of the last CPU snapshot the batch cap followed.
    /// [`NO_SNAPSHOT`] until one is followed.
    last_snapshot: AtomicI64,
    running: AtomicBool,
    close_requested: AtomicBool,
    initialized: AtomicBool,
    worker: LifecycleMutex<Option<Thread>>,
    reset_requested: AtomicU64,
    reset_completed: AtomicU64,
    reset_cleared: AtomicU64,
    in_progress: AtomicU64,
    adaptive_batch_cap: AtomicU64,
    /// The worker's meters, when the config has a registry.
    metrics: Option<Arc<CachePadded<ExecutionMetrics>>>,
    this: Weak<ControlPlaneFragment>,
}

impl ControlPlaneFragment {
    /// A fragment placed by `clone`, which a lattice's shard built: on the first effective CPU, with
    /// an SMT buddy on the second if `config` enables SMT.
    pub fn new(config: &FragmentConfig, clone: &CloneConfig) -> Result<Arc<Self>, FragmentError> {
        let directory = clone
            .cache_directory()
            .ok_or(FragmentError::NoCacheDirectory)?;
        let cpus = clone.cpus();
        let &cpu = cpus.first().ok_or(FragmentError::NoCpu)?;
        let buddy = match cpus.get(1) {
            Some(&second) if config.smt_enabled() => {
                Some(Self::on_cpu(config, clone, directory, second, None)?)
            }
            _ => None,
        };
        Self::on_cpu(config, clone, directory, cpu, buddy)
    }

    fn on_cpu(
        config: &FragmentConfig,
        clone: &CloneConfig,
        directory: &Arc<CacheDirectory>,
        cpu: usize,
        buddy: Option<Arc<Self>>,
    ) -> Result<Arc<Self>, FragmentError> {
        let topology = directory.topology();
        let info = topology
            .cpu_info(cpu)
            .ok_or(FragmentError::UnknownCpu(cpu))?;
        let p_core = topology
            .core_info(info.core)
            .is_some_and(|core| core.p_core);
        let name = format!("{}-Worker-{}", clone.shard_name(), clone.core_id());
        let executor = PinnedThreadExecutor::get_or_create_within(cpu, &name, EXECUTOR_WAIT)
            .map_err(FragmentError::Executor)?;
        let cache = ControlPlaneCache::new(
            config.cache_config(),
            clone,
            cpu,
            config.smt_enabled(),
            directory,
        );
        if let Some(buddy) = &buddy {
            cache.pair_with(buddy.cache.clone());
        }
        let body_cost = Arc::new(BodyCostView::default());
        let metrics = ExecutionMetrics::new(config.metrics(), clone.core_id(), cpu);
        let output = Arc::new(LatticeHotSource::new());
        let initial_cap = initial_batch_cap(config, &cache);
        let deep_idle = config.idle_policy().deep_idle();
        let fragment = Arc::new_cyclic(|this| Self {
            name,
            core: clone.core_id(),
            cpu,
            socket: info.socket,
            p_core,
            config: config.clone(),
            deep_idle,
            liveness: clone.liveness_registry().clone(),
            registry: directory.registry().clone(),
            cache,
            output,
            body_cost,
            executor,
            task: LifecycleMutex::new(None),
            buddy,
            lifecycle: LifecycleMutex::new(()),
            last_snapshot: AtomicI64::new(NO_SNAPSHOT),
            running: AtomicBool::new(false),
            close_requested: AtomicBool::new(false),
            initialized: AtomicBool::new(false),
            worker: LifecycleMutex::new(None),
            reset_requested: AtomicU64::new(0),
            reset_completed: AtomicU64::new(0),
            reset_cleared: AtomicU64::new(0),
            in_progress: AtomicU64::new(0),
            adaptive_batch_cap: AtomicU64::new(initial_cap),
            metrics,
            this: this.clone(),
        });
        if let Some(metrics) = &fragment.metrics {
            let source: Weak<dyn MeterSource> = Arc::downgrade(&fragment) as Weak<dyn MeterSource>;
            metrics.registry().register(source);
        }
        Ok(fragment)
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// The CPU the worker is pinned to.
    pub fn cpu(&self) -> usize {
        self.cpu
    }

    pub fn socket(&self) -> usize {
        self.socket
    }

    /// Whether the worker's core is a performance core.
    pub fn is_p_core(&self) -> bool {
        self.p_core
    }

    pub fn config(&self) -> &FragmentConfig {
        &self.config
    }

    pub fn cache(&self) -> &Arc<ControlPlaneCache> {
        &self.cache
    }

    /// The worker on the core's second CPU, if SMT gave the fragment one.
    pub fn smt_buddy(&self) -> Option<&Arc<ControlPlaneFragment>> {
        self.buddy.as_ref()
    }

    /// The largest batch the worker currently runs: lower the more pressure its CPU is under.
    pub fn batch_cap(&self) -> u64 {
        self.adaptive_batch_cap.load(Ordering::Acquire)
    }

    /// The cost of one frame body in nanoseconds, as the worker last estimated it: from a sample
    /// of the bodies it runs, one window at a time. `None` before the first full window and after a
    /// reset.
    pub fn body_cost_ns(&self) -> Option<f64> {
        self.body_cost
            .has_history()
            .then(|| self.body_cost.estimate_ns())
    }

    /// Waits up to `timeout` for the worker tasks of this fragment and its buddy to end, and to leave
    /// their executors. Cold lifecycle wait; do not call from a hot path.
    pub fn await_executors(&self, timeout: Duration) -> bool {
        let deadline = Instant::now().checked_add(timeout);
        let ended = loop {
            let ended = self
                .task
                .lock()
                .as_ref()
                .is_none_or(TaskInterrupt::is_finished);
            if ended || deadline.is_some_and(|d| Instant::now() >= d) {
                break ended;
            }
            let wait = match deadline {
                Some(d) => d
                    .saturating_duration_since(Instant::now())
                    .min(Duration::from_millis(1)),
                None => Duration::from_millis(1),
            };
            #[allow(
                clippy::disallowed_methods,
                reason = "LIFECYCLE(C22): cold wait for worker tasks to exit"
            )]
            thread::park_timeout(wait);
        };
        ended
            && self.buddy.as_ref().is_none_or(|buddy| {
                let remaining = match deadline {
                    Some(d) => d.saturating_duration_since(Instant::now()),
                    None => timeout,
                };
                buddy.await_executors(remaining)
            })
    }

    fn lock_lifecycle(&self) -> MutexGuard<'_, ()> {
        self.lifecycle.lock()
    }

    fn initial_batch_cap(&self) -> u64 {
        initial_batch_cap(&self.config, &self.cache)
    }

    /// Stops the worker without waiting for it: it finishes its cycle and exits.
    fn request_stop(&self) {
        self.close_requested.store(true, Ordering::Release);
        self.running.store(false, Ordering::Release);
        self.unpark_worker();
    }

    /// Interrupts this fragment's worker task; no other task on the executor is touched.
    fn interrupt_task(&self) {
        if let Some(task) = &*self.task.lock() {
            task.interrupt();
        }
    }

    fn unpark_worker(&self) {
        let worker = self.worker.lock().clone();
        if let Some(worker) = worker
            && worker.id() != thread::current().id()
        {
            worker.unpark();
        }
    }

    /// Clears the cache and restores the batch cap; the worker clears its own state. A closed
    /// fragment's cache is drained without waiting for a consumer.
    fn reset_shared_state(&self, closed: bool) -> u64 {
        let cleared = if closed {
            self.cache.drop_queued()
        } else {
            self.cache.reset_for_next_trial()
        };
        self.adaptive_batch_cap
            .store(self.initial_batch_cap(), Ordering::Release);
        self.last_snapshot.store(NO_SNAPSHOT, Ordering::Release);
        cleared
    }

    /// The pinned worker: registers with the lattice's registry, then runs cycles until stopped.
    fn run_worker(self: Arc<Self>) {
        let slot = self.liveness.slot(self.cpu);
        if let Some(slot) = slot {
            slot.enter(thread::current());
        }
        *self.worker.lock() = Some(thread::current());
        let mut exit = WorkerExit {
            fragment: &self,
            registered: false,
        };
        if self.close_requested.load(Ordering::Acquire) {
            return;
        }
        match affinity::current_cpu_info() {
            Some(origin) if origin.core != self.core => log::warn!(
                target: &self.name,
                "pinned to core {} CPU {} but running on {origin:?}",
                self.core,
                self.cpu
            ),
            _ => log::debug!(
                target: &self.name,
                "pinned to core {} CPU {}, P-core: {}",
                self.core,
                self.cpu,
                self.p_core
            ),
        }
        affinity::set_timer_resolution(1);
        self.registry.register();
        self.registry
            .set_worker_location(self.cache.core(), self.cache.socket());
        exit.registered = true;
        let looped = panic::catch_unwind(AssertUnwindSafe(|| self.run_owner_loop()));
        if looped.is_err() {
            log::error!(target: &self.name, "the worker loop panicked; the worker stops");
        }
    }

    fn run_owner_loop(&self) {
        let mut policy = DecisionTree::calibrated(
            self.config.idle_policy().clone(),
            BodyCost::publishing_to(self.body_cost.clone()),
        );
        let mut cycle = Cycle::new(self.cpu.wrapping_add(1), self.execution_metrics());
        let mut worker = WorkerContext::new(&self.registry);
        FlowContext::initialize();
        // The executors this worker pushes to time each frame's execute into its summary.
        let _service_time = self.metrics.clone().map(ServiceTimeSink::install);
        self.initialized.store(true, Ordering::Release);
        if self.deep_idle == DeepIdlePolicy::Disabled {
            while self.running.load(Ordering::Acquire) && !affinity::is_interrupted() {
                self.run_cycle_with::<false>(&mut policy, &mut cycle, &mut worker);
            }
        } else {
            while self.running.load(Ordering::Acquire) && !affinity::is_interrupted() {
                self.run_cycle_with::<true>(&mut policy, &mut cycle, &mut worker);
            }
        }
    }

    #[cfg(test)]
    fn run_cycle(&self, policy: &mut DecisionTree, cycle: &mut Cycle, worker: &mut WorkerContext) {
        if self.deep_idle == DeepIdlePolicy::Disabled {
            self.run_cycle_with::<false>(policy, cycle, worker);
        } else {
            self.run_cycle_with::<true>(policy, cycle, worker);
        }
    }

    fn run_cycle_with<const DEEP_IDLE: bool>(
        &self,
        policy: &mut DecisionTree,
        cycle: &mut Cycle,
        worker: &mut WorkerContext,
    ) {
        // A reset is lifecycle work; the cycle proper is the hot path.
        self.handle_reset_request(policy, cycle, worker);
        let _hot = HotScope::enter();
        let wake_epoch = if DEEP_IDLE {
            self.registry.wake_epoch()
        } else {
            0
        };
        // The cycle's drain: what the lattice's cells changed to since the last cycle (a new routing generation, a
        // parent, a cache) reaches this worker's view now, and the values it replaced are let go of. One load when
        // nothing changed.
        worker.refresh_view(&self.registry);

        let half_life = policy.idle_policy().contention_half_life();
        let (contention, upstreams) = worker
            .with_queue(&self.registry, |queue| {
                (
                    queue.adaptive_contention(cycle.now, half_life),
                    queue.cached_upstream_count(),
                )
            })
            .unwrap_or_default();
        if upstreams == 0 && self.cache.is_drained() {
            if DEEP_IDLE {
                if self.try_deep_idle_park(cycle, wake_epoch) {
                    return;
                }
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                thread::park_timeout(EMPTY_PARK);
                cycle.now = Instant::now();
                if self.registry.wake_epoch() != wake_epoch {
                    cycle.note_active();
                }
                return;
            }
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::park_timeout(EMPTY_PARK);
            return;
        }

        let mut limit = cycle.batch_size.saturating_sub(cycle.completed);
        let mut run = Run::default();
        let polls = self.config.polls();
        if limit > 0 && !self.cache.is_drained() {
            let count = self.timed(&mut run, cycle, policy, |policy, output| {
                let mut accept = |frame| policy.timed_body(|| output.accept(frame));
                if polls {
                    self.cache.poll(&mut accept, limit)
                } else {
                    self.cache.greedy(&mut accept, limit)
                }
            });
            limit -= count;
        }

        let (productive, upstreams) = worker
            .with_queue(&self.registry, |queue| {
                (
                    queue.productive_handle_count(),
                    queue.cached_upstream_count(),
                )
            })
            .unwrap_or_default();
        let registered = cycle.registered_workers;
        let rank = self.registry.thread_rank(self.cpu);
        let path = if !policy.should_idle(contention, productive, registered, rank) {
            policy.select_path(productive, upstreams, registered, contention)
        } else if cycle.probe_due(policy.idle_policy().probe_interval()) {
            // A worker that sits out sees nothing of its handles, so its view of them never changes. One
            // that stayed out for good would leave the first-ranked worker the only one to enter any handle.
            ExecutionPath::Direct
        } else {
            ExecutionPath::Idle
        };
        if path != ExecutionPath::Idle {
            cycle.entered = cycle.now;
        }

        match path {
            ExecutionPath::Direct => {
                if limit > 0 {
                    self.timed(&mut run, cycle, policy, |policy, output| {
                        worker
                            .with_queue(&self.registry, |queue| {
                                self.cache.upstream_pull_on(
                                    queue,
                                    |frame| policy.timed_body(|| output.accept(frame)),
                                    limit,
                                )
                            })
                            .unwrap_or(0)
                    });
                }
                if run.processed == 0 {
                    worker.with_queue(&self.registry, |queue| {
                        self.cache.request_on(queue, cycle.batch_size)
                    });
                }
            }
            ExecutionPath::Staged
                if limit > 0 && self.cache.local_cache_count() <= cycle.batch_size =>
            {
                worker.with_queue(&self.registry, |queue| {
                    self.cache.request_on(queue, cycle.batch_size)
                });
                cycle.now = Instant::now();
            }
            _ => {}
        }

        if run.processed == 0 {
            let mut cursor = cycle.neighbor_cursor;
            self.timed(&mut run, cycle, policy, |policy, output| {
                let mut accept = |frame| policy.timed_body(|| output.accept(frame));
                if polls {
                    self.cache
                        .steal_next::<true>(&mut accept, limit, &mut cursor)
                } else {
                    self.cache
                        .steal_next::<false>(&mut accept, limit, &mut cursor)
                }
            });
            cycle.neighbor_cursor = cursor;
        }

        if run.processed == 0 {
            if DEEP_IDLE && self.cache.is_drained() && self.try_deep_idle_park(cycle, wake_epoch) {
                return;
            }
            if path == ExecutionPath::Idle {
                let park = worker
                    .with_queue(&self.registry, |queue| {
                        policy.idle_park(queue, cycle.now, registered, productive)
                    })
                    .unwrap_or(policy.idle_policy().idle_park());
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                thread::park_timeout(park);
                cycle.now = Instant::now();
                if DEEP_IDLE && self.registry.wake_epoch() != wake_epoch {
                    cycle.note_active();
                }
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                thread::yield_now();
                return;
            }
            let park = policy.idle_policy().unproductive_park();
            if !park.is_zero()
                && worker.with_queue(&self.registry, |queue| queue.productive_handle_count())
                    == Some(0)
            {
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                thread::park_timeout(park);
                cycle.now = Instant::now();
            } else {
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                thread::yield_now();
            }
            if DEEP_IDLE && self.registry.wake_epoch() != wake_epoch {
                cycle.note_active();
            }
            return;
        }

        if DEEP_IDLE {
            cycle.note_active();
        }
        cycle.complete(
            &run,
            policy,
            self.batch_cap(),
            self.execution_metrics(),
            || self.registry.thread_count(),
        );
        #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
        std::hint::spin_loop();
    }

    #[inline]
    fn can_stay_parked(&self, wake_epoch: u64) -> bool {
        self.registry.wake_epoch() == wake_epoch
            && self.running.load(Ordering::Acquire)
            && !self.close_requested.load(Ordering::Acquire)
            && self.reset_requested.load(Ordering::Acquire)
                <= self.reset_completed.load(Ordering::Relaxed)
            && !affinity::is_interrupted()
    }

    #[cold]
    #[inline(never)]
    fn try_deep_idle_park(&self, cycle: &mut Cycle, wake_epoch: u64) -> bool {
        if !self.can_stay_parked(wake_epoch) {
            cycle.note_active();
            cycle.now = Instant::now();
            return true;
        }
        let (registered, rank) = match self.deep_idle {
            DeepIdlePolicy::ExternalWake { .. } => (
                self.registry.thread_count(),
                self.registry.thread_rank(self.cpu),
            ),
            DeepIdlePolicy::Disabled | DeepIdlePolicy::Timed { .. } => (0, None),
        };
        match cycle.deep_idle_action(self.deep_idle, registered, rank) {
            DeepIdleAction::Normal => false,
            DeepIdleAction::TimedPark(park) => {
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                thread::park_timeout(park);
                cycle.now = Instant::now();
                if self.registry.wake_epoch() != wake_epoch {
                    cycle.note_active();
                }
                true
            }
            DeepIdleAction::ExternalPark => {
                while self.can_stay_parked(wake_epoch) {
                    #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                    thread::park();
                }
                cycle.note_active();
                cycle.now = Instant::now();
                true
            }
        }
    }

    /// Runs `execute` with the worker's policy and output source, counted as in progress, and adds
    /// what it ran to `run`. Passing `policy` and `output` directly lets callers monomorphize their
    /// frame consumer without erasing it behind `dyn FnMut`.
    #[inline]
    fn timed(
        &self,
        run: &mut Run,
        cycle: &mut Cycle,
        policy: &mut DecisionTree,
        execute: impl FnOnce(&mut DecisionTree, &LatticeHotSource) -> u64,
    ) -> u64 {
        let _in_progress = InProgress::enter(&self.in_progress);
        let start = Instant::now();
        let count = execute(policy, &self.output);
        let end = Instant::now();
        if count > 0 {
            run.processed += count;
            run.elapsed += end - start;
        }
        cycle.now = end;
        count
    }

    fn execution_metrics(&self) -> Option<&ExecutionMetrics> {
        self.metrics.as_deref().map(|metrics| &**metrics)
    }

    fn handle_reset_request(
        &self,
        policy: &mut DecisionTree,
        cycle: &mut Cycle,
        worker: &mut WorkerContext,
    ) {
        let requested = self.reset_requested.load(Ordering::Acquire);
        if requested <= self.reset_completed.load(Ordering::Relaxed) {
            return;
        }
        let cleared = self.reset_shared_state(false);
        *cycle = Cycle::new(cycle.neighbor_cursor, self.execution_metrics());
        worker.with_queue(&self.registry, |queue| queue.reset_for_next_trial());
        policy.reset();
        FlowContext::with(|context| {
            if let Some(context) = context {
                context.clear_counters();
            }
        });
        self.reset_cleared.store(cleared, Ordering::Release);
        self.reset_completed.store(requested, Ordering::Release);
    }
}

impl CloneableObject for ControlPlaneFragment {
    /// A fragment placed by `config` with this fragment's settings.
    ///
    /// # Panics
    ///
    /// If the fragment cannot be built; see [`FragmentError`].
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        self.config.clone_object(config)
    }

    /// Starts the worker, and the buddy's, on their pinned executors. Does nothing while running.
    ///
    /// # Panics
    ///
    /// If the fragment is closed, or its executor is closed or rejects the worker.
    fn start(&self) {
        let _lifecycle = self.lock_lifecycle();
        assert!(
            !self.close_requested.load(Ordering::Acquire),
            "{}: cannot start a closed fragment",
            self.name
        );
        if self
            .running
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return;
        }
        if let Err(error) = self.executor.start(&self.name) {
            self.running.store(false, Ordering::Release);
            panic!("{}: cannot restart the executor: {error}", self.name);
        }
        if let Some(buddy) = &self.buddy {
            buddy.start();
        }
        let this = self.this.upgrade().expect("a live fragment is shared");
        match self
            .executor
            .submit_interruptible(move || this.run_worker())
        {
            Ok((_, interrupt)) => *self.task.lock() = Some(interrupt),
            Err(rejected) => {
                self.running.store(false, Ordering::Release);
                panic!(
                    "{}: the executor rejected the worker: {rejected}",
                    self.name
                );
            }
        }
    }

    /// Fills the buddy's cache and then this one's from the calling thread; see
    /// [`ControlPlaneCache::first_touch`].
    fn first_touch(&self) {
        if let Some(buddy) = &self.buddy {
            buddy.first_touch();
        }
        self.cache.first_touch();
    }

    fn is_started(&self) -> bool {
        self.running.load(Ordering::Acquire)
            && self.buddy.as_ref().is_none_or(|buddy| buddy.is_started())
    }

    /// Whether the worker, and the buddy's, has registered and runs cycles.
    fn ready(&self) -> bool {
        self.running.load(Ordering::Acquire)
            && self.initialized.load(Ordering::Acquire)
            && self.buddy.as_ref().is_none_or(|buddy| buddy.ready())
    }

    /// Sets the batch cap from the pressure on the worker's CPU, and passes the snapshot to the
    /// buddy and the cache. A snapshot without this CPU, or no newer than the last one followed,
    /// changes nothing here.
    ///
    /// Only the lattice's hardware monitor thread calls it.
    fn update(&self, snapshot: &CoreSnapshot) {
        if let Some(buddy) = &self.buddy {
            buddy.update(snapshot);
        }
        let Some(cpu) = snapshot
            .cpu_snapshots
            .get(self.cpu)
            .and_then(Option::as_ref)
        else {
            return;
        };
        if cpu.last_usage_ns <= self.last_snapshot.load(Ordering::Acquire) {
            return;
        }
        self.last_snapshot
            .store(cpu.last_usage_ns, Ordering::Release);
        let max = self.initial_batch_cap();
        let cap = (max as f64 - cpu.pressure * (max - 2) as f64).round() as u64;
        self.adaptive_batch_cap
            .store(cap.clamp(2, max), Ordering::Release);
        self.cache.update(snapshot);
    }

    /// Attaches the cache below `edge`.
    fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
        self.cache.attach(&edge);
    }

    /// Where the worker pushes the frames it runs. The buddy has its own.
    fn output(&self) -> Option<Arc<dyn LatticeSource>> {
        Some(self.output.clone())
    }

    /// Whether the caches are empty and neither worker holds frames.
    fn is_drained(&self) -> bool {
        self.cache.is_drained()
            && self.in_progress.load(Ordering::Acquire) == 0
            && self.buddy.as_ref().is_none_or(|buddy| buddy.is_drained())
    }

    fn set_drain_mode(&self, drain: bool) {
        self.cache.set_drain_mode(drain);
        if let Some(buddy) = &self.buddy {
            buddy.set_drain_mode(drain);
        }
    }

    /// Drops the cached frames and restores the batch cap. A running worker does it itself and
    /// also starts its policy, cycle and upstream queue over; this waits for it until `deadline`.
    /// Returns the frames dropped, the buddy's included.
    ///
    /// A closed fragment has no worker to reset: its cache is drained without waiting for the
    /// worker, which may still be inside a frame.
    ///
    /// # Panics
    ///
    /// Only if a worker that is still running has not reset by `deadline`.
    fn reset(&self, deadline: Instant) -> u64 {
        let _lifecycle = self.lock_lifecycle();
        let cleared = if self.running.load(Ordering::Acquire) {
            let request = self.reset_requested.fetch_add(1, Ordering::AcqRel) + 1;
            self.unpark_worker();
            while self.reset_completed.load(Ordering::Acquire) < request
                && self.running.load(Ordering::Acquire)
                && Instant::now() < deadline
            {
                #[allow(clippy::disallowed_methods, reason = "LIFECYCLE(C25)")]
                thread::park_timeout(RESET_POLL);
            }
            if self.reset_completed.load(Ordering::Acquire) >= request {
                self.reset_cleared.load(Ordering::Acquire)
            } else if self.running.load(Ordering::Acquire) {
                assert!(
                    self.close_requested.load(Ordering::Acquire),
                    "{}: timed out resetting the fragment on core {}",
                    self.name,
                    self.core
                );
                self.reset_shared_state(true)
            } else {
                self.reset_shared_state(self.close_requested.load(Ordering::Acquire))
            }
        } else {
            self.reset_shared_state(self.close_requested.load(Ordering::Acquire))
        };
        cleared + self.buddy.as_ref().map_or(0, |buddy| buddy.reset(deadline))
    }

    /// Interrupts this fragment's worker task, and the buddy's, and releases their uses of the
    /// executors. An executor another fragment still uses is left running, with that fragment's
    /// worker untouched.
    fn dump_locks(&self) {
        self.interrupt_task();
        self.executor.release();
        if let Some(buddy) = &self.buddy {
            buddy.dump_locks();
        }
    }

    fn core(&self) -> Option<usize> {
        Some(self.core)
    }

    fn liveness_registry(&self) -> Option<Arc<CloneLivenessRegistry>> {
        Some(self.liveness.clone())
    }

    fn metrics_registry(&self) -> Option<Arc<MetricsRegistry>> {
        self.config.metrics_registry()
    }

    /// Stops both workers, then closes the buddy and the cache, releases this fragment's use of the
    /// executor, and takes their meters out of their registries. The workers exit after their
    /// current cycle; what the cache holds stays in it. Only this fragment's own tasks are
    /// interrupted: the executor closes when its last user releases it, so a fragment of another
    /// lattice on the same CPU keeps running.
    fn close(&self) {
        let _lifecycle = self.lock_lifecycle();
        self.request_stop();
        if let Some(buddy) = &self.buddy {
            buddy.request_stop();
            buddy.close();
        }
        self.interrupt_task();
        self.executor.release();
        self.cache.close();
        if let Some(metrics) = &self.metrics {
            metrics.registry().remove(ptr::from_ref(self).cast());
        }
        log::debug!(target: &self.name, "closed");
    }
}

impl CloneableObject for FragmentConfig {
    /// A [`ControlPlaneFragment`] placed by `config`.
    ///
    /// # Panics
    ///
    /// If the fragment cannot be built; see [`FragmentError`].
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        match ControlPlaneFragment::new(self, config) {
            Ok(fragment) => fragment,
            Err(error) => panic!(
                "cannot build the fragment of core {}: {error}",
                config.core_id()
            ),
        }
    }

    /// The fragments' registry, or else their caches'.
    fn metrics_registry(&self) -> Option<Arc<MetricsRegistry>> {
        self.registry()
            .or_else(|| self.cache_config().registry())
            .cloned()
    }
}

impl MeterSource for ControlPlaneFragment {
    fn collect(&self, out: &mut Vec<Meter>) {
        if let Some(metrics) = &self.metrics {
            metrics.collect(self.in_progress.load(Ordering::Acquire), out);
        }
    }
}

/// The largest batch: the configured maximum, capped by the cache's capacity, and at least two.
fn initial_batch_cap(config: &FragmentConfig, cache: &ControlPlaneCache) -> u64 {
    config
        .max_batch_size()
        .get()
        .min(cache.frame_quota())
        .max(2)
}

/// What an empty cycle should do under a [`DeepIdlePolicy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeepIdleAction {
    Normal,
    TimedPark(Duration),
    ExternalPark,
}

/// The worker's own state between cycles.
struct Cycle {
    batch_size: u64,
    completed: u64,
    registered_workers: usize,
    now: Instant,
    /// When the worker last chose a path that enters its handles (any but Idle).
    entered: Instant,
    /// When the current uninterrupted run of empty cycles began.
    idle_since: Option<Instant>,
    neighbor_cursor: usize,
    /// What the worker's meters report from, when metrics are on.
    flow: Option<ExecutionFlow>,
}

impl Cycle {
    /// A cycle state; with `metrics`, keeping the flow the worker's meters report from.
    fn new(neighbor_cursor: usize, metrics: Option<&ExecutionMetrics>) -> Self {
        let now = Instant::now();
        Self {
            batch_size: 2,
            completed: 0,
            registered_workers: 0,
            now,
            entered: now,
            idle_since: None,
            neighbor_cursor,
            flow: metrics.map(ExecutionFlow::new),
        }
    }

    /// Clears the deep-idle timer after processed work or a wake.
    #[inline]
    fn note_active(&mut self) {
        self.idle_since = None;
    }

    /// Advances empty-cycle tracking and returns the deep-idle action for this cycle.
    fn deep_idle_action(
        &mut self,
        policy: DeepIdlePolicy,
        registered: usize,
        rank: Option<usize>,
    ) -> DeepIdleAction {
        match policy {
            DeepIdlePolicy::Disabled => DeepIdleAction::Normal,
            DeepIdlePolicy::Timed { after, park } => {
                let since = *self.idle_since.get_or_insert(self.now);
                if self.now.saturating_duration_since(since) >= after {
                    DeepIdleAction::TimedPark(park)
                } else {
                    DeepIdleAction::Normal
                }
            }
            DeepIdlePolicy::ExternalWake { after } => {
                let primary = registered <= 1 || rank.is_none_or(|r| r <= 1);
                if primary {
                    self.idle_since = None;
                    return DeepIdleAction::Normal;
                }
                let since = *self.idle_since.get_or_insert(self.now);
                if self.now.saturating_duration_since(since) >= after {
                    DeepIdleAction::ExternalPark
                } else {
                    DeepIdleAction::Normal
                }
            }
        }
    }

    /// Whether the worker has sat out the handles for `interval` (as of the cycle's last clock read): its next cycle
    /// enters one although the policy says to sit out.
    fn probe_due(&self, interval: Duration) -> bool {
        self.now.saturating_duration_since(self.entered) >= interval
    }

    /// Counts `run` toward the batch and its time toward `policy`, and with `metrics` toward the
    /// worker's frame count and flow. At the end of a batch, starts the next, sized by `policy`
    /// within `cap`, takes the current count of `workers`, and reports the flow to `metrics`.
    fn complete(
        &mut self,
        run: &Run,
        policy: &mut DecisionTree,
        cap: u64,
        metrics: Option<&ExecutionMetrics>,
        workers: impl FnOnce() -> usize,
    ) {
        self.completed += run.processed;
        policy.record_execution(run.elapsed, run.processed);
        let measured = match (metrics, self.flow.as_mut()) {
            (Some(metrics), Some(flow)) => {
                metrics.record_frames(run.processed);
                flow.record(self.now, run, metrics);
                flow.publish(metrics);
                Some((metrics, flow))
            }
            _ => None,
        };
        if self.completed >= self.batch_size {
            self.completed = 0;
            self.batch_size = policy.complete_batch(cap);
            self.registered_workers = workers();
            if let Some((metrics, flow)) = measured {
                flow.report(metrics);
            }
        }
    }
}

/// The service time and throughput of a worker's productive cycles (upstream `CycleState`'s
/// `serviceTimeRecorder` and `throughputRecorder`). The worker publishes their statistics to its
/// flow meters after each productive cycle, and its throughput summary samples the rate at the end
/// of each batch. A reset of the worker starts them over.
struct ExecutionFlow {
    /// The mean time, in nanoseconds, each productive cycle's frames took in `execute`.
    service_time: FlowRecorder,
    /// Frames of each productive cycle, whose rate is the throughput.
    throughput: FlowRecorder,
    /// The service-time summary's count and sum at the last cycle.
    timed: (u64, f64),
}

impl ExecutionFlow {
    fn new(metrics: &ExecutionMetrics) -> Self {
        Self {
            service_time: FlowRecorder::new(),
            throughput: FlowRecorder::new(),
            timed: metrics.service_time_totals(),
        }
    }

    /// Records a productive cycle that ended at `now`, its frames' `execute` timed in `metrics`.
    fn record(&mut self, now: Instant, run: &Run, metrics: &ExecutionMetrics) {
        let (count, sum) = metrics.service_time_totals();
        let (bodies, nanos) = (count - self.timed.0, sum - self.timed.1);
        self.timed = (count, sum);
        if bodies > 0 {
            let per_frame = (nanos / bodies as f64).round().max(1.0) as i64;
            self.service_time.record_units_at(now, per_frame);
        }
        self.throughput
            .record_units_at(now, run.processed.min(i64::MAX as u64) as i64);
    }

    /// Publishes the recorders' current statistics to `metrics`' flow meters, once measured.
    fn publish(&self, metrics: &ExecutionMetrics) {
        if let Some(stats) = FlowStats::of_units(&self.service_time) {
            metrics.publish_service_time(&stats);
        }
        if let Some(stats) = FlowStats::of_rate(&self.throughput, NANOS_PER_SECOND) {
            metrics.publish_throughput(&stats);
        }
    }

    /// Records the current rate in `metrics`' throughput summary, once measured and positive.
    fn report(&self, metrics: &ExecutionMetrics) {
        let throughput = self.throughput.average_units_over_time();
        if throughput.is_finite() && throughput > 0.0 {
            metrics.report_throughput(throughput);
        }
    }
}

/// What a cycle has run so far.
#[derive(Default)]
struct Run {
    processed: u64,
    elapsed: Duration,
}

/// Counts an execution in progress until dropped. The fragment's worker is the only writer, so each change is a
/// load and a release store; other threads read the count.
struct InProgress<'a>(&'a AtomicU64);

impl<'a> InProgress<'a> {
    fn enter(count: &'a AtomicU64) -> Self {
        count.store(count.load(Ordering::Relaxed) + 1, Ordering::Release);
        Self(count)
    }
}

impl Drop for InProgress<'_> {
    fn drop(&mut self) {
        self.0
            .store(self.0.load(Ordering::Relaxed) - 1, Ordering::Release);
    }
}

/// Worker-local handles resolved once at worker startup so hot cycles avoid per-call TLS and
/// registry-list scans while remaining re-entrancy safe.
struct WorkerContext {
    queue: Option<ThreadQueueHandle>,
    view: Option<ViewHandle>,
}

impl WorkerContext {
    fn new(registry: &Arc<UpstreamRegistry>) -> Self {
        Self {
            queue: registry.thread_queue_handle(),
            view: registry.view_handle(),
        }
    }

    #[inline]
    fn refresh_view(&self, registry: &Arc<UpstreamRegistry>) {
        match &self.view {
            Some(view) => view.refresh(),
            None => registry.refresh_view(),
        }
    }

    #[inline]
    fn with_queue<R>(
        &self,
        registry: &Arc<UpstreamRegistry>,
        f: impl FnOnce(&mut UpstreamQueue) -> R,
    ) -> Option<R> {
        match &self.queue {
            Some(handle) => handle.with(f),
            None => registry.with_thread_queue(f),
        }
    }
}

/// Undoes the worker's registration and publishes that it stopped, however the worker ends.
struct WorkerExit<'a> {
    fragment: &'a ControlPlaneFragment,
    registered: bool,
}

impl Drop for WorkerExit<'_> {
    fn drop(&mut self) {
        let fragment = self.fragment;
        fragment.initialized.store(false, Ordering::Release);
        if self.registered {
            fragment.registry.remove_thread();
        }
        FlowContext::clear();
        *fragment.worker.lock() = None;
        fragment.running.store(false, Ordering::Release);
        if let Some(slot) = fragment.liveness.slot(fragment.cpu) {
            slot.exit();
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/control_plane/fragment.rs"]
mod tests;
