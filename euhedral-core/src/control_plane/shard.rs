use super::cache::CacheDirectory;
use super::countdown::{Countdown, Done};
use crate::config::CloneConfig;
use crate::flow_control::{LatticeEdge, LatticeNode, LatticeVertex, Router};
use crate::generics::CloneableObject;
use crate::utils::spin_wait;
use crate::utils::task_pool::TaskPool;
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard, HotScope, LifecycleMutex, Mailbox};
use euhedral_hardware_utils::monitor::{CoreSnapshot, SocketSnapshot};
use euhedral_hardware_utils::topology::EffectiveSocketTopology;
use euhedral_hardware_utils::util::CpuSet;
use std::error::Error;
use std::fmt;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

type ObjectClone = Arc<dyn CloneableObject>;

struct Restart {
    clone: ObjectClone,
    retirement: Option<Done>,
}

/// Sentinel value for [`ControlPlaneShard::version`] before any socket topology has been applied.
const NO_VERSION: u64 = u64::MAX;

/// Returned when a shard is still rebalancing at a reset's deadline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RebalanceTimedOut {
    pub name: String,
}

impl fmt::Display for RebalanceTimedOut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "timed out waiting for {} to finish rebalancing",
            self.name
        )
    }
}

impl Error for RebalanceTimedOut {}

#[derive(Default)]
struct State {
    started: bool,
    primed: bool,
    rebalancing: bool,
    shutdown_scheduled: bool,
    /// Bumped on every start, shutdown and close, so work begun for one run of the shard can tell
    /// that the shard has moved on.
    generation: u64,
    version: Option<u64>,
    cores_to_drain: usize,
    distributor: Option<Arc<LatticeVertex>>,
    upstream: Option<Arc<LatticeEdge>>,
    pool: Option<Arc<TaskPool>>,
    core_handles: Vec<Option<Arc<LatticeEdge>>>,
    clones: Vec<Option<ObjectClone>>,
    active_cores: Vec<usize>,
}

/// The control plane of one socket: keeps a clone of a [`CloneableObject`] on each of the socket's
/// effective cores and routes the socket's frames among them.
///
/// Frames arrive through the edge the shard is [started](Self::start) with, and a core distributor
/// (a [`LatticeVertex`]) routes them to the edge of one core, below which that core's clone sits.
/// Frames route by hash, except that a frame with a
/// [`CacheLocal`](crate::flow_control::RoutingPolicy::CacheLocal) policy goes to its origin's core
/// while that core is active.
///
/// When the socket's topology changes, the shard stops ingest, spawns clones for new cores, drains
/// every existing clone, closes those whose cores are gone or that fail to drain in time (replacing
/// the latter), and reopens ingest. A clone is closed only once no routing generation can still
/// send it frames.
pub struct ControlPlaneShard {
    socket: usize,
    name: String,
    cloneable: ObjectClone,
    shutdown_timeout: Duration,
    directory: Arc<CacheDirectory>,
    core_span: usize,
    /// Cold lifecycle state touched by startup, rebalance, shutdown, close, reset, and observer
    /// queries.
    state: LifecycleMutex<State>,
    restart: LifecycleMutex<Option<Restart>>,
    /// Atomic mirrors read lock-free on steady-state ticks and status queries.
    started: AtomicBool,
    primed: AtomicBool,
    rebalancing: AtomicBool,
    version: AtomicU64,
    cores_to_drain: AtomicUsize,
    active_core_count: AtomicUsize,
    /// Single-consumer steady-state clone table owned by [`update`](Self::update).
    tick_view: ClaimCell<Box<[(usize, ObjectClone)]>>,
    /// Single-consumer mailbox handing updated `(core, clone)` slices from cold lifecycle
    /// transitions to `tick_view`.
    pending_clones: Mailbox<Box<[(usize, ObjectClone)]>>,
    this: Weak<ControlPlaneShard>,
}

impl ControlPlaneShard {
    /// A shard for `socket` of `directory`'s lattice that clones `cloneable` onto cores with ids
    /// below `core_span`. Clones get `shutdown_timeout` to drain before they are closed.
    pub fn new(
        directory: &Arc<CacheDirectory>,
        socket: usize,
        name: impl Into<String>,
        cloneable: ObjectClone,
        shutdown_timeout: Duration,
        core_span: usize,
    ) -> Arc<Self> {
        Arc::new_cyclic(|this| Self {
            socket,
            name: name.into(),
            cloneable,
            shutdown_timeout,
            directory: directory.clone(),
            core_span,
            state: LifecycleMutex::new(State::default()),
            restart: LifecycleMutex::new(None),
            started: AtomicBool::new(false),
            primed: AtomicBool::new(false),
            rebalancing: AtomicBool::new(false),
            version: AtomicU64::new(NO_VERSION),
            cores_to_drain: AtomicUsize::new(0),
            active_core_count: AtomicUsize::new(0),
            tick_view: ClaimCell::new(Box::default()),
            pending_clones: Mailbox::new(),
            this: this.clone(),
        })
    }

    pub fn socket(&self) -> usize {
        self.socket
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Wakes all parked worker threads in this shard's lattice registry.
    ///
    /// Thread safe and lock-free; safe to call from any thread, including from inside a frame.
    pub fn wake(&self) {
        self.directory.registry().wake_workers();
    }

    fn arc(&self) -> Arc<Self> {
        self.this.upgrade().expect("a live shard is shared")
    }

    /// Publishes `state`'s active `(core, clone)` table into `pending_clones` for steady-state
    /// ticks. Must be called while holding `self.state`.
    fn publish_clones(&self, state: &State) {
        let list: Box<[(usize, ObjectClone)]> = state
            .active_cores
            .iter()
            .filter_map(|&core| Some((core, state.clones[core].clone()?)))
            .collect();
        self.active_core_count
            .store(state.active_cores.len(), Ordering::Release);
        self.pending_clones.replace(list);
    }

    /// The number of cores with a clone.
    pub fn active_cores(&self) -> usize {
        self.active_core_count.load(Ordering::Acquire)
    }

    /// Whether the shard is running and every clone is ready.
    pub fn is_started(&self) -> bool {
        if !self.started.load(Ordering::Acquire) {
            return false;
        }
        let clones = {
            let state = self.state.lock();
            if !state.started {
                return false;
            }
            state.clones.clone()
        };
        clones.iter().flatten().all(|clone| clone.ready())
    }

    /// Whether the shard is running, ready or not.
    pub fn is_running(&self) -> bool {
        self.started.load(Ordering::Acquire)
    }

    /// Whether the shard is rebalancing; it takes no frames meanwhile.
    pub fn is_rebalancing(&self) -> bool {
        self.rebalancing.load(Ordering::Acquire)
    }

    /// Whether every clone has finished its work. A stopped shard is drained; a rebalancing one is
    /// not.
    pub fn is_drained(&self) -> bool {
        if !self.started.load(Ordering::Acquire) {
            return true;
        }
        if self.rebalancing.load(Ordering::Acquire) {
            return false;
        }
        let clones = {
            let state = self.state.lock();
            if !state.started {
                return true;
            }
            if state.rebalancing {
                return false;
            }
            state.clones.clone()
        };
        clones.iter().flatten().all(|clone| clone.is_drained())
    }

    /// Starts the shard below `upstream` and places clones by `topology`, passing each its core's
    /// share of `snapshot` if there is one. Does nothing while running.
    pub fn start(
        &self,
        snapshot: Option<&SocketSnapshot>,
        topology: &EffectiveSocketTopology,
        upstream: Arc<LatticeEdge>,
    ) {
        let distributor = {
            let mut state = self.state.lock();
            if state.started {
                return;
            }
            log::info!(target: &self.name, "starting");
            let distributor = LatticeVertex::with_router(
                self.directory.registry(),
                format!("{}-CoreDistributor", self.name),
                self.core_span,
                Router::ShardCore,
                None,
            );
            *state = State {
                started: true,
                generation: state.generation + 1,
                distributor: Some(distributor.clone()),
                upstream: Some(upstream.clone()),
                pool: Some(Arc::new(TaskPool::new(
                    &format!("{}-ExecutorService", self.name),
                    self.core_span,
                ))),
                core_handles: vec![None; self.core_span],
                clones: vec![None; self.core_span],
                ..State::default()
            };
            self.pending_clones.replace(Box::default());
            self.primed.store(false, Ordering::Release);
            self.rebalancing.store(false, Ordering::Release);
            self.version.store(NO_VERSION, Ordering::Release);
            self.cores_to_drain.store(0, Ordering::Release);
            self.active_core_count.store(0, Ordering::Release);
            self.started.store(true, Ordering::Release);
            distributor
        };
        if distributor.add_upstream_node(&*upstream).is_err() {
            unreachable!("a new distributor is open");
        }
        self.update(snapshot, topology);
    }

    /// Passes each clone its core's share of `snapshot`, or rebalances if the topology changed.
    /// Ticks with running clones take no lifecycle lock and allocate nothing. A steady-state tick
    /// returns immediately if another tick is already in flight.
    pub fn update(&self, snapshot: Option<&SocketSnapshot>, topology: &EffectiveSocketTopology) {
        if !self.started.load(Ordering::Acquire) {
            log::error!(target: &self.name, "cannot update a shard that is not started");
            return;
        }
        if self.rebalancing.load(Ordering::Acquire) {
            log::warn!(
                target: &self.name,
                "cannot update while rebalancing; {} cores left to drain",
                self.cores_to_drain.load(Ordering::Relaxed)
            );
            return;
        }
        let primed = self.primed.load(Ordering::Acquire);
        let version = self.version.load(Ordering::Acquire);
        if !primed {
            let _cold = HotScope::leave();
            log::info!(target: &self.name, "priming clones for socket topology v{}", topology.version);
            self.handle_topology_change(snapshot, topology);
            return;
        }
        if version != topology.version {
            let _cold = HotScope::leave();
            log::warn!(
                target: &self.name,
                "the topology changed; rebalancing for socket topology v{}",
                topology.version
            );
            self.handle_topology_change(snapshot, topology);
            return;
        }

        let Some(mut view) = self.tick_view.try_claim() else {
            return;
        };
        let result = panic::catch_unwind(AssertUnwindSafe(|| {
            if let Some(next) = self.pending_clones.take() {
                *view = next;
            }
            for (core, clone) in view.iter() {
                if let Some(snapshot) = core_snapshot(snapshot, *core) {
                    self.update_tick_clone(*core, clone, snapshot);
                }
            }
        }));
        self.release_tick_view(view);
        if let Err(panic) = result {
            panic::resume_unwind(panic);
        }
    }

    fn update_tick_clone(&self, core: usize, clone: &ObjectClone, snapshot: &CoreSnapshot) {
        if !clone.is_started() {
            let _cold = HotScope::leave();
            {
                let state = self.state.lock();
                if !Self::owns_clone(&state, core, clone) {
                    return;
                }
                *self.restart.lock() = Some(Restart {
                    clone: clone.clone(),
                    retirement: None,
                });
            }
            let result = panic::catch_unwind(AssertUnwindSafe(|| {
                log::trace!(target: &self.name, "starting the clone on core {core}");
                clone.start();
            }));
            let restart = self.restart.lock().take().unwrap();
            if let Some(retire) = restart.retirement {
                retire();
            }
            if let Err(panic) = result {
                panic::resume_unwind(panic);
            }
            if !Self::owns_clone(&self.state.lock(), core, clone) {
                return;
            }
        }
        clone.update(snapshot);
    }

    fn owns_clone(state: &State, core: usize, clone: &ObjectClone) -> bool {
        state
            .clones
            .get(core)
            .and_then(Option::as_ref)
            .is_some_and(|active| Arc::ptr_eq(active, clone))
    }

    /// A restart callback may retire its own clone, so its caller finishes that cleanup.
    fn defer_restart_retirement(&self, clone: &ObjectClone, retire: Done) -> Option<Done> {
        let _cold = HotScope::leave();
        let mut restart = self.restart.lock();
        if let Some(restart) = restart.as_mut()
            && Arc::ptr_eq(&restart.clone, clone)
        {
            let previous = restart.retirement.take();
            restart.retirement = Some(Box::new(move || {
                if let Some(previous) = previous {
                    previous();
                }
                retire();
            }));
            return None;
        }
        Some(retire)
    }

    /// Releases the view and pairs with a racing stop's fenced publication. Ordinary
    /// publications may wait until the next tick.
    fn release_tick_view<'a>(&'a self, mut view: ClaimGuard<'a, Box<[(usize, ObjectClone)]>>) {
        loop {
            if let Some(next) = self.pending_clones.take() {
                *view = next;
            }
            view.release_seq_cst();
            if self.pending_clones.is_empty_seq_cst() {
                return;
            }
            let Some(next_view) = self.tick_view.try_claim() else {
                return;
            };
            view = next_view;
        }
    }

    fn handle_topology_change(
        &self,
        snapshot: Option<&SocketSnapshot>,
        topology: &EffectiveSocketTopology,
    ) {
        let (distributor, old_clones, handles, first, generation, pool) = {
            let mut state = self.state.lock();
            if state.rebalancing || !state.started {
                return;
            }
            let Some(distributor) = state.distributor.clone() else {
                return;
            };
            state.rebalancing = true;
            state.version = Some(topology.version);
            self.rebalancing.store(true, Ordering::Release);
            self.version.store(topology.version, Ordering::Release);
            distributor.set_drain(true);
            for core in topology
                .effective_cores
                .iter()
                .filter(|&core| core < self.core_span)
            {
                if state.core_handles[core].is_none() {
                    state.core_handles[core] = Some(self.core_edge(&distributor));
                }
            }
            (
                distributor,
                state.clones.clone(),
                state.core_handles.clone(),
                !state.primed,
                state.generation,
                state.pool.clone(),
            )
        };

        log::info!(target: &self.name, "creating new clones");
        let cores: Vec<usize> = topology
            .effective_cores
            .iter()
            .filter(|&core| core < self.core_span)
            .collect();
        let mut next = vec![None; self.core_span];
        let mut spawned = Vec::new();
        for &core in &cores {
            match &old_clones[core] {
                Some(clone) => {
                    next[core] = Some(clone.clone());
                    let (this, clone) = (self.arc(), clone.clone());
                    let core_snapshot = core_snapshot(snapshot, core).cloned();
                    run_on(pool.as_deref(), move || {
                        let state = this.state.lock();
                        if state.started && state.generation == generation {
                            update_clone(&this.name, &clone, core_snapshot.as_ref());
                        }
                    });
                }
                None => {
                    let clone = self.spawn_clone(
                        core,
                        handles[core].clone(),
                        core_cpus(topology, core),
                        core_snapshot(snapshot, core),
                        true,
                    );
                    spawned.push(clone.clone());
                    next[core] = Some(clone);
                }
            }
        }

        {
            let mut state = self.state.lock();
            if !state.started || state.generation != generation {
                drop(state);
                let deadline = self.deadline();
                for clone in spawned {
                    close_clone(&self.name, &clone, deadline);
                }
                return;
            }
            state.clones = next;
            state.active_cores = cores;
            self.publish_clones(&state);
            if !distributor.set_downstream_mapping(&state.active_cores, &nodes(&state.core_handles))
            {
                log::error!(target: &self.name, "the core distributor refused a prepared mapping");
            }
        }
        self.directory.registry().wake_workers();

        if first {
            let (clones, idle) = {
                let state = self.state.lock();
                (state.clones.clone(), state.active_cores.is_empty())
            };
            for clone in clones.iter().flatten() {
                clone.set_drain_mode(false);
            }
            distributor.set_drain(idle);
            let mut state = self.state.lock();
            if state.started && state.generation == generation {
                state.primed = true;
                state.rebalancing = false;
                self.primed.store(true, Ordering::Release);
                self.rebalancing.store(false, Ordering::Release);
            }
            log::info!(target: &self.name, "priming complete");
        } else {
            self.drain_and_prune(old_clones, handles, snapshot, topology, generation);
        }
    }

    fn core_edge(&self, distributor: &LatticeVertex) -> Arc<LatticeEdge> {
        LatticeEdge::new(
            self.directory.registry(),
            distributor.edge().drain_flag().clone(),
        )
    }

    /// Clones the object onto `core`, attaches it below `handle`, starts it and passes it the
    /// core's utilization.
    fn spawn_clone(
        &self,
        core: usize,
        handle: Option<Arc<LatticeEdge>>,
        cpus: CpuSet,
        snapshot: Option<&CoreSnapshot>,
        drain: bool,
    ) -> ObjectClone {
        log::trace!(target: &self.name, "spawning a clone on core {core}");
        let clone = self.cloneable.clone_object(
            &CloneConfig::new(self.name.clone(), core, cpus)
                .with_cache_directory(self.directory.clone()),
        );
        if let Some(handle) = handle {
            clone.clone().input_edge(handle);
        }
        clone.set_drain_mode(drain);
        clone.start();
        if let Some(snapshot) = snapshot {
            clone.update(snapshot);
        }
        clone
    }

    /// Drains every clone of the previous run and closes those not in the new one, then reopens
    /// ingest once all have drained.
    fn drain_and_prune(
        &self,
        old_clones: Vec<Option<ObjectClone>>,
        mut old_handles: Vec<Option<Arc<LatticeEdge>>>,
        snapshot: Option<&SocketSnapshot>,
        topology: &EffectiveSocketTopology,
        generation: u64,
    ) {
        log::info!(target: &self.name, "draining and pruning clones");
        let mut tasks = Vec::new();
        let pool = {
            let mut state = self.state.lock();
            if !state.started || state.generation != generation {
                drop(state);
                for (core, clone) in old_clones.into_iter().enumerate() {
                    if let Some(clone) = clone
                        && !topology.effective_cores.contains(core)
                    {
                        let retiring = old_handles.get_mut(core).and_then(Option::take);
                        self.retire_clone(clone, retiring);
                    }
                }
                return;
            }
            for (core, clone) in old_clones.into_iter().enumerate() {
                let Some(clone) = clone else {
                    continue;
                };
                state.cores_to_drain += 1;
                let dead = state.clones[core].is_none();
                if dead {
                    log::info!(target: &self.name, "removing the clone on core {core}");
                    state.core_handles[core] = None;
                }
                tasks.push(DrainTask {
                    core,
                    clone,
                    dead,
                    retiring: old_handles.get_mut(core).and_then(Option::take),
                    cpus: core_cpus(topology, core),
                    snapshot: core_snapshot(snapshot, core).cloned(),
                    generation,
                });
            }
            self.cores_to_drain
                .store(state.cores_to_drain, Ordering::Release);
            if tasks.is_empty() {
                self.restart_ingest(&mut state);
            }
            state.pool.clone()
        };
        for task in &tasks {
            task.clone.set_drain_mode(true);
        }
        self.directory.registry().wake_workers();
        for task in tasks {
            let this = self.arc();
            run_on(pool.as_deref(), move || this.finish_drain(task));
        }
    }

    fn finish_drain(&self, task: DrainTask) {
        let DrainTask {
            core,
            clone,
            dead,
            retiring,
            cpus,
            snapshot,
            generation,
        } = task;
        let deadline = self.deadline();
        let mut drained = false;
        spin_wait::await_while(|| {
            drained = clone.is_drained();
            !drained && Instant::now() < deadline
        });
        let close = dead || !drained;

        let mut state = self.state.lock();
        if !state.started || state.generation != generation {
            drop(state);
            if close {
                self.retire_clone(clone, retiring);
            }
            return;
        }
        if close && !dead {
            log::info!(target: &self.name, "restarting the clone on core {core}");
            let distributor = state
                .distributor
                .clone()
                .expect("a started shard has a distributor");
            let handle = self.core_edge(&distributor);
            state.core_handles[core] = Some(handle.clone());
            let replacement = self.spawn_clone(core, Some(handle), cpus, snapshot.as_ref(), true);
            state.clones[core] = Some(replacement);
        }
        state.cores_to_drain -= 1;
        self.cores_to_drain
            .store(state.cores_to_drain, Ordering::Release);
        let restarted = state.cores_to_drain == 0;
        if restarted {
            log::info!(target: &self.name, "drain complete");
            self.restart_ingest(&mut state);
        }
        drop(state);
        if restarted {
            self.directory.registry().wake_workers();
        }
        if close {
            self.retire_clone(clone, retiring);
        }
    }

    /// Closes `clone` once no routing generation reaches its `retiring` handle.
    fn retire_clone(&self, clone: ObjectClone, retiring: Option<Arc<LatticeEdge>>) {
        let (name, timeout) = (self.name.clone(), self.shutdown_timeout);
        let restarting = clone.clone();
        let shard = self.arc();
        let retire = move || {
            let close = Box::new(move || {
                close_clone(&name, &clone, spin_wait::deadline_after(timeout));
            });
            if let Some(close) = shard.defer_restart_retirement(&restarting, close) {
                close();
            }
        };
        match retiring {
            Some(handle) => handle.defer_retirement(Box::new(retire)),
            None => retire(),
        }
    }

    /// Maps the active cores and reopens ingest, once no clone is left to drain.
    fn restart_ingest(&self, state: &mut State) {
        if !state.started || state.cores_to_drain != 0 {
            return;
        }
        let Some(distributor) = state.distributor.clone() else {
            return;
        };
        log::info!(target: &self.name, "restarting ingest");
        self.publish_clones(state);
        if !distributor.set_downstream_mapping(&state.active_cores, &nodes(&state.core_handles)) {
            log::error!(target: &self.name, "the core distributor refused the restart mapping");
        }
        for clone in state.clones.iter().flatten() {
            clone.set_drain_mode(false);
        }
        distributor.set_drain(state.active_cores.is_empty());
        state.rebalancing = false;
        self.rebalancing.store(false, Ordering::Release);
    }

    /// Shuts the shard down once no routing generation can send it frames any more, draining and
    /// closing every clone, then calls `done`. Calls `done` at once if the shard is not running or
    /// its shutdown is already under way.
    pub fn shut_down(&self, done: impl FnOnce() + Send + 'static) {
        let done: Done = Box::new(done);
        let (incoming, generation) = {
            let mut state = self.state.lock();
            if !state.started || state.shutdown_scheduled {
                drop(state);
                done();
                return;
            }
            state.shutdown_scheduled = true;
            (state.upstream.clone(), state.generation)
        };
        let this = self.arc();
        let shutdown = move || this.shut_down_now(generation, done);
        match incoming {
            Some(edge) => edge.defer_retirement(Box::new(shutdown)),
            None => shutdown(),
        }
    }

    fn shut_down_now(&self, generation: u64, done: Done) {
        let Some(stopped) = self.stop(Some(generation)) else {
            done();
            return;
        };
        log::info!(target: &self.name, "shutting down");
        if let Some(distributor) = stopped.distributor {
            distributor.close();
        }
        let countdown = Countdown::new(stopped.clones.len(), done);
        let (deadline, timeout) = (self.deadline(), self.shutdown_timeout);
        let mut ready = Vec::new();
        for (core, clone) in stopped.clones {
            log::trace!(target: &self.name, "shutting down the clone on core {core}");
            let (name, tick) = (self.name.clone(), Tick(countdown.clone()));
            let restarting = clone.clone();
            let retire: Done = Box::new(move || {
                let _tick = tick;
                spin_wait::await_while(|| !clone.is_drained() && Instant::now() < deadline);
                if !clone.is_drained() {
                    log::error!(target: &name, "the clone on core {core} timed out; forcing shutdown");
                }
                close_clone(&name, &clone, spin_wait::deadline_after(timeout));
            });
            let mut restart = self.restart.lock();
            if let Some(restart) = restart.as_mut()
                && Arc::ptr_eq(&restart.clone, &restarting)
            {
                let registry = self.directory.registry().clone();
                restart.retirement = Some(Box::new(move || {
                    restarting.set_drain_mode(true);
                    registry.wake_workers();
                    retire();
                }));
            } else {
                drop(restart);
                restarting.set_drain_mode(true);
                ready.push(retire);
            }
        }
        self.directory.registry().wake_workers();
        for retire in ready {
            run_on(stopped.pool.as_deref(), retire);
        }
        if let Some(pool) = stopped.pool {
            pool.shutdown();
        }
        log::info!(target: &self.name, "shutdown complete");
    }

    /// Closes the shard and every clone right away: tells their workers to stop and frees what
    /// their caches hold, without waiting for a worker still inside a frame. If a clone's restart
    /// callback is in progress, it finishes that clone's cleanup when it exits.
    pub fn close(&self) {
        let Some(stopped) = self.stop(None) else {
            return;
        };
        log::info!(target: &self.name, "closing");
        if let Some(distributor) = stopped.distributor {
            distributor.close();
        }
        self.directory.registry().wake_workers();
        let mut clones = Vec::new();
        for (_, clone) in stopped.clones {
            let mut restart = self.restart.lock();
            if let Some(restart) = restart.as_mut()
                && Arc::ptr_eq(&restart.clone, &clone)
            {
                let name = self.name.clone();
                restart.retirement = Some(Box::new(move || {
                    close_workers(&name, &clone);
                    clear_clone(&name, &clone, Instant::now());
                }));
            } else {
                clones.push(clone);
            }
        }
        for clone in &clones {
            close_workers(&self.name, clone);
        }
        let now = Instant::now();
        for clone in &clones {
            clear_clone(&self.name, clone, now);
        }
        // Queued drain tasks still run: each closes its clone once it sees the shard has stopped.
        if let Some(pool) = stopped.pool {
            pool.shutdown();
        }
        log::info!(target: &self.name, "closed");
    }

    /// Stops the run, if it is `generation` (or any run with `None`), and hands back what it held.
    fn stop(&self, generation: Option<u64>) -> Option<Stopped> {
        let (stopped, old_view) = {
            let mut state = self.state.lock();
            if !state.started || generation.is_some_and(|generation| generation != state.generation)
            {
                return None;
            }
            let generation = state.generation + 1;
            let previous = std::mem::replace(
                &mut *state,
                State {
                    generation,
                    ..State::default()
                },
            );
            self.started.store(false, Ordering::Release);
            self.primed.store(false, Ordering::Release);
            self.rebalancing.store(false, Ordering::Release);
            self.version.store(NO_VERSION, Ordering::Release);
            self.cores_to_drain.store(0, Ordering::Release);
            self.active_core_count.store(0, Ordering::Release);
            self.pending_clones.replace_seq_cst(Box::default());
            // Clear `tick_view` inside `self.state` so a subsequent `start()` cannot publish a new
            // run's clones before this clear runs; drop the old slice after unlocking so
            // `CloneableObject::drop` never runs under `self.state`. If a tick holds `tick_view`,
            // its `release_seq_cst` Dekker re-check drains `pending_clones`.
            let old_view = if let Some(mut view) = self.tick_view.try_claim() {
                let old_view = std::mem::take(&mut *view);
                drop(self.pending_clones.take());
                old_view
            } else {
                Box::default()
            };
            let clones = previous
                .clones
                .into_iter()
                .enumerate()
                .filter_map(|(core, clone)| Some((core, clone?)))
                .collect();
            (
                Stopped {
                    clones,
                    distributor: previous.distributor,
                    pool: previous.pool,
                },
                old_view,
            )
        };
        drop(old_view);
        Some(stopped)
    }

    /// Drains every clone, clears what each holds for the current trial, and reopens ingest.
    /// Returns how many buffered frames the clones dropped.
    pub fn reset_for_next_trial(&self, deadline: Instant) -> Result<u64, RebalanceTimedOut> {
        spin_wait::await_while(|| self.is_rebalancing() && Instant::now() < deadline);
        let (distributor, clones) = {
            let state = self.state.lock();
            if !state.started {
                return Ok(0);
            }
            if state.rebalancing {
                return Err(RebalanceTimedOut {
                    name: self.name.clone(),
                });
            }
            let Some(distributor) = state.distributor.clone() else {
                return Ok(0);
            };
            (distributor, state.clones.clone())
        };
        distributor.set_drain(true);
        let clones: Vec<ObjectClone> = clones.into_iter().flatten().collect();
        for clone in &clones {
            clone.set_drain_mode(true);
        }
        let reopen = Reopen {
            distributor: &distributor,
            clones: &clones,
        };
        Ok(reopen
            .clones
            .iter()
            .map(|clone| clone.reset(deadline))
            .sum())
    }

    fn deadline(&self) -> Instant {
        spin_wait::deadline_after(self.shutdown_timeout)
    }
}

/// What a stopped run held.
struct Stopped {
    clones: Vec<(usize, ObjectClone)>,
    distributor: Option<Arc<LatticeVertex>>,
    pool: Option<Arc<TaskPool>>,
}

/// A clone of the previous run waiting to drain.
struct DrainTask {
    core: usize,
    clone: ObjectClone,
    /// Whether the clone's core is gone.
    dead: bool,
    /// The edge the clone was fed through.
    retiring: Option<Arc<LatticeEdge>>,
    cpus: CpuSet,
    snapshot: Option<CoreSnapshot>,
    generation: u64,
}

/// Reopens ingest when dropped, so a panicking reset still reopens it.
struct Reopen<'a> {
    distributor: &'a LatticeVertex,
    clones: &'a [ObjectClone],
}

impl Drop for Reopen<'_> {
    fn drop(&mut self) {
        for clone in self.clones {
            clone.set_drain_mode(false);
        }
        self.distributor.set_drain(false);
    }
}

/// Ticks its countdown when dropped, so a clone that panics while shutting down still counts.
struct Tick(Arc<Countdown>);

impl Drop for Tick {
    fn drop(&mut self) {
        self.0.tick();
    }
}

/// The handles as lattice nodes, for a vertex mapping.
pub(super) fn nodes(handles: &[Option<Arc<LatticeEdge>>]) -> Vec<Option<Arc<dyn LatticeNode>>> {
    handles
        .iter()
        .map(|handle| handle.clone().map(|handle| handle as Arc<dyn LatticeNode>))
        .collect()
}

fn core_snapshot(snapshot: Option<&SocketSnapshot>, core: usize) -> Option<&CoreSnapshot> {
    snapshot?.core_snapshots.get(core)?.as_ref()
}

fn core_cpus(topology: &EffectiveSocketTopology, core: usize) -> CpuSet {
    topology
        .effective_core_to_cpu
        .get(core)
        .cloned()
        .flatten()
        .unwrap_or_default()
}

fn run_on(pool: Option<&TaskPool>, task: impl FnOnce() + Send + 'static) {
    match pool {
        Some(pool) => pool.execute_or_run(task),
        None => task(),
    }
}

fn update_clone(name: &str, clone: &ObjectClone, snapshot: Option<&CoreSnapshot>) {
    let Some(snapshot) = snapshot else {
        return;
    };
    if !clone.is_started() {
        let _cold = HotScope::leave();
        log::trace!(target: name, "starting the clone on core {}", snapshot.core_id);
        clone.start();
    }
    clone.update(snapshot);
}

/// Closes `clone`, waits until `deadline` for its workers to stop, drops the frames it still holds,
/// and dumps its locks. A caller whose drain wait is over takes a fresh deadline for this. It is
/// safe where no other core's worker can still route to the clone; to close several clones
/// together, see [`close_clones`].
fn close_clone(name: &str, clone: &ObjectClone, deadline: Instant) {
    close_workers(name, clone);
    workers_stopped(name, clone, deadline);
    clear_clone(name, clone, deadline);
}

/// Closes `clone`, which tells its workers to stop.
fn close_workers(name: &str, clone: &ObjectClone) {
    if panic::catch_unwind(AssertUnwindSafe(|| clone.close())).is_err() {
        log::error!(target: name, "failed to close the clone on core {:?}", clone.core());
    }
}

/// Waits until `deadline` for the workers of a closed `clone` to stop, and warns if one has not.
fn workers_stopped(name: &str, clone: &ObjectClone, deadline: Instant) {
    let stopped = clone
        .liveness_registry()
        .is_none_or(|registry| registry.await_termination(deadline));
    if !stopped {
        log::warn!(
            target: name,
            "timed out waiting for the workers of the clone on core {:?}; clearing it anyway",
            clone.core()
        );
    }
}

/// Drops the frames a closed `clone` holds and dumps its locks. One pass empties it once the
/// workers have stopped; a worker that has not stopped is drained around.
fn clear_clone(name: &str, clone: &ObjectClone, deadline: Instant) {
    if panic::catch_unwind(AssertUnwindSafe(|| clone.reset(deadline))).is_err() {
        log::error!(target: name, "failed to clear the clone on core {:?}", clone.core());
    }
    clone.dump_locks();
}

#[cfg(test)]
#[path = "../../tests/unit/control_plane/shard/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/unit/control_plane/shard.rs"]
mod closed_clone_frames;
