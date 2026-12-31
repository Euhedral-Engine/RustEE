use super::*;
use crate::config::CacheConfig;
use crate::control_plane::testing::{
    PATIENCE, PinnedTurn, SINGLE_CORE, SMT_CORE, pinned_turn, wait_until,
};
use crate::flow_control::testing::{TestReceiver, frame};
use crate::flow_control::upstream_queue::note_routed_push;
use crate::flow_control::{Claim, LatticeNode, UpstreamHandle};
use crate::frames::{Failure, FrameBox};
use crate::generics::{LatticeReceiver, LatticeTerminal};
use crate::metrics::CAP_FACTOR_SUFFIX;
use crate::utils::StopWatch;
use euhedral_data_structures::sync::HotScope;
use euhedral_hardware_utils::monitor::{HardwareUtilization, HardwareUtilizationParts};
use euhedral_hardware_utils::topology::Topology;
use euhedral_hardware_utils::topology::source::{CoreKind, LogicalCpu, TopologyInput, normalize};
use euhedral_hardware_utils::util::CpuSet;
use std::collections::VecDeque;
use std::sync::Condvar;
use std::sync::mpsc;
use std::sync::{Mutex, PoisonError};

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

fn directory() -> Arc<CacheDirectory> {
    CacheDirectory::new(UpstreamRegistry::new(), Topology::system().clone())
}

/// A fragment under test, closed with its workers gone when dropped.
struct Fixture {
    directory: Arc<CacheDirectory>,
    edge: Arc<LatticeEdge>,
    fragment: Arc<ControlPlaneFragment>,
    receiver: Arc<Gate>,
    buddy_receiver: Arc<Gate>,
    _serial: PinnedTurn,
}

impl Fixture {
    /// A fragment of `config` on `cpus` of `core`, below an edge, its outputs into gates.
    fn new(config: &FragmentConfig, core: usize, cpus: &[usize]) -> Self {
        let serial = pinned_turn();
        let directory = directory();
        let clone = CloneConfig::new("test", core, cpus.iter().copied().collect())
            .with_cache_directory(directory.clone());
        let fragment = ControlPlaneFragment::new(config, &clone).unwrap();
        let edge = LatticeEdge::new(directory.registry(), Default::default());
        fragment.clone().input_edge(edge.clone());
        let receiver = Gate::new();
        fragment.output().unwrap().add_downstream(receiver.clone());
        let buddy_receiver = Gate::new();
        if let Some(buddy) = fragment.smt_buddy() {
            buddy
                .output()
                .unwrap()
                .add_downstream(buddy_receiver.clone());
        }
        Self {
            directory,
            edge,
            fragment,
            receiver,
            buddy_receiver,
            _serial: serial,
        }
    }

    /// A fragment with an SMT buddy, or `None` on a host without two CPUs on a core.
    fn smt() -> Option<Self> {
        let (core, cpus) = SMT_CORE.as_ref()?;
        Some(Self::new(&FragmentConfig::default(), *core, &cpus[..2]))
    }

    /// A fragment on one CPU, or `None` on a host this process cannot pin to.
    fn single() -> Option<Self> {
        let (core, cpu) = (*SINGLE_CORE)?;
        Some(Self::new(&FragmentConfig::default(), core, &[cpu]))
    }

    fn started(self) -> Self {
        self.fragment.start();
        wait_until("the workers to get ready", || self.fragment.ready());
        self
    }

    fn registry(&self) -> &Arc<UpstreamRegistry> {
        self.directory.registry()
    }

    /// Every frame the outputs received.
    fn received(&self) -> Vec<u64> {
        let mut received = self.receiver.received();
        received.extend(self.buddy_receiver.received());
        received.sort_unstable();
        received
    }

    /// A snapshot of the fragment's core at `timestamp_ns` with `pressure` on every CPU.
    fn snapshot(&self, timestamp_ns: i64, pressure: f64) -> CoreSnapshot {
        let topology = Topology::system();
        let utilization = HardwareUtilization::new(HardwareUtilizationParts {
            timestamp_ns,
            quota_cpus: topology.cpu_count() as f64,
            global_effective_cpus: topology.cpu_set().clone(),
            per_quota_cpu_pressure: vec![pressure; topology.cpu_span()],
            ..Default::default()
        });
        let core = self.fragment.core;
        let cpus = &topology.core_info(core).unwrap().cpus;
        utilization.core_snapshot(core, cpus, cpus.len() as f64)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        self.receiver.open();
        self.buddy_receiver.open();
        self.fragment.close();
        let deadline = Instant::now() + PATIENCE;
        let stopped = self.fragment.liveness.await_termination(deadline);
        let terminated = self.fragment.await_executors(PATIENCE);
        if !thread::panicking() {
            assert!(stopped && terminated, "the workers did not stop");
        }
    }
}

/// Records what reaches it, holding the pusher at a frame it was told to stop at until opened.
#[derive(Default)]
struct Gate {
    received: Mutex<Vec<u64>>,
    stop_at: Mutex<Option<u64>>,
    holding: Condvar,
    held: AtomicBool,
    /// Makes the push that follows the release panic instead of delivering the frame.
    fail_on_release: AtomicBool,
    /// The frames pushed while the pushing thread was inside a hot scope.
    pushed_hot: AtomicU64,
}

impl Gate {
    fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    fn received(&self) -> Vec<u64> {
        lock(&self.received).clone()
    }

    fn stop_at(&self, id: u64) {
        *lock(&self.stop_at) = Some(id);
    }

    fn open(&self) {
        *lock(&self.stop_at) = None;
        self.holding.notify_all();
    }

    fn fail_on_release(&self) {
        self.fail_on_release.store(true, Ordering::Release);
    }

    fn is_holding(&self) -> bool {
        self.held.load(Ordering::Acquire)
    }
}

impl LatticeTerminal for Gate {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Gate {
    fn push(&self, frame: FrameBox) {
        let id = frame.header().id_hash();
        if HotScope::active() {
            self.pushed_hot.fetch_add(1, Ordering::AcqRel);
        }
        let mut stop_at = lock(&self.stop_at);
        while *stop_at == Some(id) {
            self.held.store(true, Ordering::Release);
            stop_at = self
                .holding
                .wait(stop_at)
                .unwrap_or_else(PoisonError::into_inner);
        }
        self.held.store(false, Ordering::Release);
        drop(stop_at);
        assert!(
            !self.fail_on_release.load(Ordering::Acquire),
            "the receiver fails on frame {id}"
        );
        lock(&self.received).push(id);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// Hands out queued frames to whichever worker pulls.
#[derive(Default)]
struct Source {
    frames: Mutex<VecDeque<FrameBox>>,
    requested: AtomicU64,
}

impl Source {
    fn with(frames: impl IntoIterator<Item = FrameBox>) -> Arc<Self> {
        Arc::new(Self {
            frames: Mutex::new(frames.into_iter().collect()),
            ..Default::default()
        })
    }
}

impl UpstreamHandle for Source {
    fn sequence(&self) -> u64 {
        0
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> Option<u64> {
        let mut pulled = 0;
        while pulled < demand {
            let next = {
                let mut frames = lock(&self.frames);
                match frames.front() {
                    Some(frame) if !stop(frame) => frames.pop_front(),
                    _ => None,
                }
            };
            let Some(frame) = next else {
                break;
            };
            consumer(frame);
            pulled += 1;
        }
        Some(pulled)
    }

    fn request(&self, _claim: &mut Claim, demand: u64) {
        self.requested.fetch_add(demand, Ordering::AcqRel);
    }

    fn is_complete(&self) -> bool {
        false
    }
}

/// An unordered frame with routing hash `hash`.
fn unordered(id: u64, hash: u64) -> FrameBox {
    let mut frame = frame(id);
    frame.header_mut().set_routing_hash(hash);
    frame
}

/// A topology of one CPU, `cpu`, that this host does not have.
fn foreign_topology(cpu: usize) -> Topology {
    normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus: vec![LogicalCpu {
            id: cpu,
            socket_key: "linux:package:0000000000".to_string(),
            die_key: "linux:die:0000000000".to_string(),
            core_key: "linux:core:0000000000".to_string(),
            kind: CoreKind::Unknown,
        }],
        caches: Vec::new(),
    })
    .unwrap()
}

#[test]
fn a_fragment_needs_a_lattice_a_cpu_and_an_executor() {
    let config = FragmentConfig::default();
    let new = |clone: &CloneConfig| ControlPlaneFragment::new(&config, clone).err();

    let unplaced = CloneConfig::new("test", 0, CpuSet::from_iter([0]));
    assert_eq!(new(&unplaced), Some(FragmentError::NoCacheDirectory));
    let placed = |cpus: &[usize], directory: &Arc<CacheDirectory>| {
        CloneConfig::new("test", 0, cpus.iter().copied().collect())
            .with_cache_directory(directory.clone())
    };
    assert_eq!(new(&placed(&[], &directory())), Some(FragmentError::NoCpu));
    let absent = Topology::system().cpu_span() + 1000;
    assert_eq!(
        new(&placed(&[absent], &directory())),
        Some(FragmentError::UnknownCpu(absent))
    );
    let foreign = CacheDirectory::new(UpstreamRegistry::new(), foreign_topology(absent));
    assert!(matches!(
        new(&placed(&[absent], &foreign)),
        Some(FragmentError::Executor(_))
    ));

    assert_eq!(
        FragmentError::NoCacheDirectory.to_string(),
        "the clone config names no cache directory"
    );
    assert_eq!(
        FragmentError::NoCpu.to_string(),
        "the clone config has no effective CPU"
    );
    assert_eq!(
        FragmentError::UnknownCpu(7).to_string(),
        "CPU 7 is not in the lattice's topology"
    );
    let error = new(&placed(&[absent], &foreign)).unwrap().to_string();
    assert!(error.starts_with("no pinned executor: "), "{error}");
}

#[test]
#[should_panic(expected = "cannot build the fragment of core 3: the clone config names no cache")]
fn cloning_the_config_without_a_lattice_panics() {
    FragmentConfig::default().clone_object(&CloneConfig::new("test", 3, CpuSet::from_iter([0])));
}

#[test]
fn a_fragment_is_placed_by_its_clone() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fragment = &fixture.fragment;
    let (core, cpu) = SINGLE_CORE.unwrap();
    let topology = Topology::system();
    assert_eq!(fragment.name(), format!("test-Worker-{core}"));
    assert_eq!(fragment.cpu(), cpu);
    assert_eq!(CloneableObject::core(&**fragment), Some(core));
    assert_eq!(fragment.socket(), topology.cpu_info(cpu).unwrap().socket);
    assert_eq!(
        fragment.is_p_core(),
        topology.core_info(core).unwrap().p_core
    );
    assert!(fragment.smt_buddy().is_none());
    assert!(fragment.cache().sibling().is_none());
    assert_eq!(fragment.cache().cpu(), cpu);
    assert_eq!(fragment.config().max_batch_size().get(), 4096);
    assert_eq!(
        fragment.batch_cap(),
        fragment.cache().frame_quota().clamp(2, 4096)
    );
    assert_eq!(
        fragment.liveness_registry().unwrap().cpus(),
        &CpuSet::from_iter([cpu])
    );
    assert!(fragment.cache().edge().parent().is_some());
    assert!(!fragment.is_started());
    assert!(!fragment.ready());
    assert!(fragment.is_drained());
}

#[test]
fn smt_gives_the_fragment_a_buddy_on_the_second_cpu() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fragment = &fixture.fragment;
    let (_, cpus) = SMT_CORE.as_ref().unwrap();
    let buddy = fragment.smt_buddy().unwrap();
    assert_eq!(fragment.cpu(), cpus[0]);
    assert_eq!(buddy.cpu(), cpus[1]);
    assert!(buddy.smt_buddy().is_none());
    assert!(Arc::ptr_eq(
        fragment.cache().sibling().unwrap(),
        buddy.cache()
    ));
    assert!(buddy.cache().edge().parent().is_none());
    assert!(!Arc::ptr_eq(
        &fragment.output().unwrap(),
        &buddy.output().unwrap()
    ));
}

#[test]
fn without_smt_a_two_cpu_core_runs_one_worker() {
    let Some((core, cpus)) = SMT_CORE.as_ref() else {
        return;
    };
    let config = FragmentConfig::default().with_smt_enabled(false);
    let fixture = Fixture::new(&config, *core, &cpus[..2]);
    assert!(fixture.fragment.smt_buddy().is_none());
    assert_eq!(fixture.fragment.cpu(), cpus[0]);
}

#[test]
fn started_workers_register_and_run_the_cores_frames() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    let buddy = fragment.smt_buddy().unwrap();
    assert!(fragment.is_started());
    assert_eq!(fixture.registry().thread_count(), 2);
    assert!(
        fragment
            .liveness
            .workers()
            .iter()
            .all(|worker| worker.running)
    );

    for id in 0..200 {
        fixture.edge.push_downstream(unordered(id, id * 7 + 1000));
    }

    wait_until("every frame to run", || fixture.received().len() == 200);
    assert_eq!(fixture.received(), (0..200).collect::<Vec<_>>());
    // The odd lane ran on the buddy.
    let buddy_ran = fixture.buddy_receiver.received();
    assert!(!buddy_ran.is_empty());
    assert!(buddy_ran.iter().all(|id| (id * 7 + 1000) % 2 == 1));
    wait_until("the fragment to drain", || fragment.is_drained());
    assert!(buddy.is_drained());
}

#[cfg(debug_assertions)]
#[test]
fn a_worker_cycle_runs_inside_a_hot_scope() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    for id in 0..50 {
        fixture.edge.push_downstream(unordered(id, id + 1));
    }
    wait_until("every frame to run", || {
        fixture.receiver.received().len() == 50
    });
    // The output receiver is reached on the worker, from inside the cycle.
    assert_eq!(fixture.receiver.pushed_hot.load(Ordering::Acquire), 50);
    // This thread is no worker.
    assert!(!HotScope::active());
}

#[test]
fn workers_run_frames_from_their_upstreams() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    let source = Source::with((0..500).map(|id| unordered(id, id + 1)));
    fixture.registry().add_handle(source.clone());

    // The 500th frame can run inside the worker's last productive pull; with nothing run, a later direct cycle asks
    // its upstreams for a batch. So the wait covers both.
    wait_until(
        "every upstream frame to run and a cycle that ran nothing to request",
        || fixture.receiver.received().len() == 500 && source.requested.load(Ordering::Acquire) > 0,
    );
    let mut received = fixture.receiver.received();
    received.sort_unstable();
    assert_eq!(received, (0..500).collect::<Vec<_>>());
}

#[test]
fn closing_stops_the_workers_and_retires_the_caches() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    let buddy = fragment.smt_buddy().unwrap().clone();

    fragment.close();

    assert!(
        fragment
            .liveness
            .await_termination(Instant::now() + PATIENCE)
    );
    assert!(!fragment.is_started() && !buddy.is_started());
    assert!(!fragment.ready());
    assert!(fragment.cache().is_closed() && buddy.cache().is_closed());
    assert!(fragment.executor.is_closed() && buddy.executor.is_closed());
    // A worker leaves the registry before it reports that it stopped.
    assert_eq!(fixture.registry().thread_count(), 0);
    let restarted = panic::catch_unwind(AssertUnwindSafe(|| fragment.start()));
    let message = restarted.unwrap_err();
    let message = message.downcast_ref::<String>().unwrap();
    assert!(
        message.contains("cannot start a closed fragment"),
        "{message}"
    );
}

#[test]
fn starting_twice_runs_one_worker() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    fixture.fragment.start();
    thread::sleep(Duration::from_millis(20));
    assert_eq!(fixture.registry().thread_count(), 1);
}

#[test]
fn dumping_locks_interrupts_the_workers() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    fragment.dump_locks();
    assert!(
        fragment
            .liveness
            .await_termination(Instant::now() + PATIENCE)
    );
    assert!(!fragment.is_started());
    assert!(fragment.smt_buddy().unwrap().executor.is_closed());
}

/// A started fragment of its own on `core`'s `cpu`, below its own edge, its output into a gate.
fn started_on(core: usize, cpu: usize) -> (Arc<ControlPlaneFragment>, Arc<LatticeEdge>, Arc<Gate>) {
    let directory = directory();
    let clone = CloneConfig::new("test", core, CpuSet::from_iter([cpu]))
        .with_cache_directory(directory.clone());
    let fragment = ControlPlaneFragment::new(&FragmentConfig::default(), &clone).unwrap();
    let edge = LatticeEdge::new(directory.registry(), Default::default());
    fragment.clone().input_edge(edge.clone());
    let gate = Gate::new();
    fragment.output().unwrap().add_downstream(gate.clone());
    fragment.start();
    wait_until("the worker to get ready", || fragment.ready());
    (fragment, edge, gate)
}

/// Pushes `count` frames from `first` into `edge` and waits for `gate` to receive them all.
fn run_frames(edge: &LatticeEdge, gate: &Gate, first: u64, count: u64) {
    for id in first..first + count {
        edge.push_downstream(unordered(id, id + 1));
    }
    wait_until("the frames to run", || {
        let received = gate.received();
        (first..first + count).all(|id| received.contains(&id))
    });
}

#[test]
fn replacement_clone_on_same_core_keeps_running() {
    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _serial = pinned_turn();
    // A shard that cannot drain a clone in time starts a replacement on the same core while the old
    // clone's worker is still on the CPU's executor, then closes the old clone.
    let (old, old_edge, old_gate) = started_on(core, cpu);
    run_frames(&old_edge, &old_gate, 0, 10);
    let (replacement, edge, gate) = started_on(core, cpu);

    old.close();
    old.dump_locks();
    assert!(old.liveness.await_termination(Instant::now() + PATIENCE));
    assert!(!old.is_started());

    assert!(replacement.is_started() && replacement.ready());
    assert!(!replacement.executor.is_closed());
    run_frames(&edge, &gate, 100, 50);
    assert!(replacement.is_started(), "the replacement's worker stays");

    replacement.close();
    assert!(
        replacement
            .liveness
            .await_termination(Instant::now() + PATIENCE)
    );
    // The replacement was the executor's last user.
    assert!(replacement.await_executors(PATIENCE));
    assert!(replacement.executor.is_closed());
}

#[test]
fn dumping_locks_interrupts_only_the_fragments_own_worker() {
    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _serial = pinned_turn();
    let (first, _, _) = started_on(core, cpu);
    let (second, edge, gate) = started_on(core, cpu);

    first.dump_locks();
    assert!(first.liveness.await_termination(Instant::now() + PATIENCE));
    assert!(second.is_started() && !second.executor.is_closed());
    run_frames(&edge, &gate, 0, 20);

    first.close();
    second.close();
    assert!(second.liveness.await_termination(Instant::now() + PATIENCE));
    assert!(second.await_executors(PATIENCE));
}

#[test]
fn a_reset_before_start_clears_the_caches_and_the_cap() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fragment = &fixture.fragment;
    for id in 0..10 {
        fixture.edge.push_downstream(unordered(id, id + 100));
    }
    assert_eq!(fragment.cache().local_cache_count(), 5);
    let full = fragment.batch_cap();
    fragment.update(&fixture.snapshot(10, 1.0));
    assert_eq!(fragment.batch_cap(), 2);

    assert_eq!(fragment.reset(Instant::now()), 10);

    assert!(fragment.is_drained());
    assert_eq!(fragment.batch_cap(), full);
    // The last snapshot is forgotten too: an older one is followed again.
    fragment.update(&fixture.snapshot(5, 1.0));
    assert_eq!(fragment.batch_cap(), 2);
}

#[test]
fn a_running_worker_resets_itself() {
    struct OpenOnDrop<'a>(&'a Gate);
    impl Drop for OpenOnDrop<'_> {
        fn drop(&mut self) {
            self.0.open();
        }
    }

    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    fixture.receiver.stop_at(0);
    fixture.edge.push_downstream(unordered(0, 2));
    wait_until("the worker to hold frame 0", || {
        fixture.receiver.is_holding()
    });
    assert!(!fragment.is_drained());
    for id in 1..50 {
        fixture.edge.push_downstream(unordered(id, 2));
    }

    let cleared = thread::scope(|scope| {
        let open = OpenOnDrop(&fixture.receiver);
        let reset = scope.spawn(|| fragment.reset(Instant::now() + PATIENCE));
        wait_until("the reset to be requested", || {
            fragment.reset_requested.load(Ordering::Acquire) > 0 || reset.is_finished()
        });
        drop(open);
        reset.join().unwrap()
    });

    wait_until("the fragment to drain", || fragment.is_drained());
    assert_eq!(fragment.reset_completed.load(Ordering::Acquire), 1);
    assert!(cleared > 0);
    assert_eq!(fixture.receiver.received().len() as u64 + cleared, 50);
}

#[test]
fn a_worker_that_cannot_reset_in_time_fails_the_reset() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    fixture.receiver.stop_at(0);
    fixture.edge.push_downstream(unordered(0, 2));
    wait_until("the worker to hold frame 0", || {
        fixture.receiver.is_holding()
    });

    let deadline = Instant::now() + Duration::from_millis(20);
    let reset = panic::catch_unwind(AssertUnwindSafe(|| fixture.fragment.reset(deadline)));

    let message = reset.unwrap_err();
    let message = message.downcast_ref::<String>().unwrap();
    assert!(message.contains("timed out resetting"), "{message}");
    fixture.receiver.open();
}

#[test]
fn a_worker_that_ends_while_a_trial_reset_waits_lets_the_reset_clear() {
    struct OpenOnDrop<'a>(&'a Gate);
    impl Drop for OpenOnDrop<'_> {
        fn drop(&mut self) {
            self.0.open();
        }
    }

    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    fixture.receiver.stop_at(0);
    fixture.edge.push_downstream(unordered(0, u64::MAX));
    wait_until("the worker to hold frame 0", || {
        fixture.receiver.is_holding()
    });
    for id in 1..6 {
        fixture.edge.push_downstream(unordered(id, 0));
    }
    // Opening the gate makes the worker's loop panic, so it ends without acknowledging the reset.
    fixture.receiver.fail_on_release();

    let cleared = thread::scope(|scope| {
        let open = OpenOnDrop(&fixture.receiver);
        let reset = scope.spawn(|| fragment.reset(Instant::now() + PATIENCE));
        wait_until("the reset to be requested", || {
            fragment.reset_requested.load(Ordering::Acquire) > 0 || reset.is_finished()
        });
        drop(open);
        reset.join().unwrap()
    });

    assert_eq!(
        cleared, 5,
        "the frames queued behind the frame that ended the worker"
    );
    assert!(fragment.is_drained());
}

#[test]
fn a_closed_fragment_drops_its_queued_frames_while_its_worker_is_stuck_in_a_frame() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    fixture.receiver.stop_at(0);
    fixture.edge.push_downstream(unordered(0, u64::MAX));
    wait_until("the worker to hold frame 0", || {
        fixture.receiver.is_holding()
    });
    for id in 1..6 {
        fixture.edge.push_downstream(unordered(id, 0));
    }

    fixture.fragment.close();
    let dropped = fixture
        .fragment
        .reset(Instant::now() + Duration::from_millis(20));

    assert_eq!(dropped, 5, "the frames queued behind the stuck frame");
    fixture.receiver.open();
}

#[test]
fn pressure_lowers_the_batch_cap_of_both_workers() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fragment = &fixture.fragment;
    let buddy = fragment.smt_buddy().unwrap();
    let max = fragment.batch_cap();
    assert!(max > 2);

    fragment.update(&fixture.snapshot(10, 0.5));
    let half = (max as f64 - 0.5 * (max - 2) as f64).round() as u64;
    assert_eq!(fragment.batch_cap(), half);
    assert_eq!(buddy.batch_cap(), half);
    assert!(fragment.cache().cap_factor() < 1.0);

    // Stale snapshots are ignored, the cache's cap included.
    let factor = fragment.cache().cap_factor();
    fragment.update(&fixture.snapshot(10, 0.0));
    fragment.update(&fixture.snapshot(9, 0.0));
    assert_eq!(fragment.batch_cap(), half);
    assert_eq!(fragment.cache().cap_factor(), factor);

    fragment.update(&fixture.snapshot(11, 0.0));
    assert_eq!(fragment.batch_cap(), max);
    fragment.update(&fixture.snapshot(12, 1.0));
    assert_eq!(fragment.batch_cap(), 2);
}

#[test]
fn a_snapshot_of_another_core_changes_nothing() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fragment = &fixture.fragment;
    let max = fragment.batch_cap();
    let utilization = HardwareUtilization::new(HardwareUtilizationParts {
        timestamp_ns: 10,
        per_quota_cpu_pressure: vec![1.0; Topology::system().cpu_span()],
        ..Default::default()
    });
    fragment.update(&utilization.core_snapshot(0, &CpuSet::new(), 1.0));
    assert_eq!(fragment.batch_cap(), max);
    assert_eq!(fragment.cache().cap_factor(), 1.0);
}

#[test]
fn a_small_cache_or_batch_size_caps_the_batch() {
    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let config =
        FragmentConfig::default().with_max_batch_size(std::num::NonZeroU64::new(1).unwrap());
    let fixture = Fixture::new(&config, core, &[cpu]);
    assert_eq!(fixture.fragment.batch_cap(), 2);
    drop(fixture);

    let config =
        FragmentConfig::default().with_max_batch_size(std::num::NonZeroU64::new(u64::MAX).unwrap());
    let fixture = Fixture::new(&config, core, &[cpu]);
    assert_eq!(
        fixture.fragment.batch_cap(),
        fixture.fragment.cache().frame_quota()
    );
}

#[test]
fn drain_mode_and_first_touch_reach_both_workers() {
    let Some((core, cpus)) = SMT_CORE.as_ref() else {
        return;
    };
    let config = FragmentConfig::default()
        .with_cache_config(CacheConfig::default().with_max_pooled_chunks(8));
    let fixture = Fixture::new(&config, *core, &cpus[..2]);
    let fragment = &fixture.fragment;
    let buddy = fragment.smt_buddy().unwrap();

    fragment.set_drain_mode(true);
    assert!(fragment.cache().edge().drain_flag().load(Ordering::Acquire));
    assert!(buddy.cache().edge().drain_flag().load(Ordering::Acquire));
    fragment.set_drain_mode(false);
    assert!(!buddy.cache().edge().drain_flag().load(Ordering::Acquire));

    fragment.first_touch();
    assert!(fragment.cache().pooled_chunks() > 0);
    assert!(buddy.cache().pooled_chunks() > 0);
}

#[test]
fn the_policy_times_a_sample_of_bodies() {
    let view = Arc::new(BodyCostView::default());
    let mut cost = BodyCost::publishing_to(view.clone());
    let output = Arc::new(LatticeHotSource::new());
    let receiver = TestReceiver::new();
    output.clone().add_downstream(receiver.clone());
    // The first push of every interval is timed: the 32nd sample is push 31 * interval.
    let interval = StopWatch::DEFAULT_INTERVAL.get();
    for id in 0..31 * interval {
        cost.timed(|| output.accept(frame(id)));
    }
    assert!(!view.has_history());
    cost.timed(|| output.accept(frame(0)));
    assert!(view.has_history());
    assert_eq!(receiver.received().len() as u64, 31 * interval + 1);
}

#[test]
fn the_config_clones_into_fragments() {
    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _serial = pinned_turn();
    let clone =
        CloneConfig::new("test", core, CpuSet::from_iter([cpu])).with_cache_directory(directory());
    let config = FragmentConfig::default().with_smt_enabled(false);
    let made = config.clone_object(&clone);
    assert_eq!(made.core(), Some(core));
    assert!(made.output().is_some());
    made.close();

    let fragment = ControlPlaneFragment::new(&config, &clone).unwrap();
    let again = fragment.clone_object(&clone);
    assert_eq!(again.core(), Some(core));
    again.close();
    fragment.close();
}

#[test]
fn frames_on_the_buddys_lane_keep_the_pair_undrained() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    fixture.edge.push_downstream(unordered(1, 3));
    assert!(fixture.fragment.cache().is_drained());
    assert!(!fixture.fragment.is_drained());
}

#[test]
fn a_stopped_buddy_stops_the_pair() {
    let Some(fixture) = Fixture::smt() else {
        return;
    };
    let fixture = fixture.started();
    let buddy = fixture.fragment.smt_buddy().unwrap();
    buddy.close();
    assert!(!fixture.fragment.is_started());
    assert!(!fixture.fragment.ready());
}

#[test]
fn a_frame_in_a_workers_hands_keeps_it_undrained_and_closing_does_not_wait() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    fixture.receiver.stop_at(0);
    fixture
        .registry()
        .add_handle(Source::with([unordered(0, 2)]));
    wait_until("the worker to hold frame 0", || {
        fixture.receiver.is_holding()
    });
    assert!(fragment.cache().is_drained());
    assert!(!fragment.is_drained());

    fragment.close();
    assert!(!fragment.is_started());
    fixture.receiver.open();
    wait_until("the fragment to drain", || fragment.is_drained());
}

#[test]
fn an_idle_worker_visits_one_peer_per_cycle_in_cpu_order() {
    use std::num::NonZeroU64;

    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let span = Topology::system().cpu_span();
    if span < 3 {
        return;
    }
    for batch in [
        FragmentConfig::DEFAULT_MAX_BATCH_SIZE,
        NonZeroU64::new(2).unwrap(),
    ] {
        let config = FragmentConfig::default().with_max_batch_size(batch);
        let fixture = Fixture::new(&config, core, &[cpu]);
        let peer = |slot| {
            ControlPlaneCache::new(
                config.cache_config(),
                &CloneConfig::new("peer", 0, CpuSet::from_iter([slot])),
                slot,
                false,
                &fixture.directory,
            )
        };
        let first = peer((cpu + 1) % span);
        let second = peer((cpu + span - 1) % span);
        second.push(unordered(2, 99));

        let registry = fixture.registry();
        registry.register_with(|| Some(cpu));
        registry.add_handle(Source::with([]));
        let mut worker = WorkerContext::new(registry);
        let mut policy = DecisionTree::with_thresholds(
            quick_idle(),
            BodyCost::new(),
            Duration::from_micros(1),
            Duration::from_micros(1),
        );
        let mut cycle = Cycle::new(cpu, None);
        let mut visit = || {
            fixture
                .fragment
                .run_cycle(&mut policy, &mut cycle, &mut worker)
        };
        visit();
        assert!(
            fixture.receiver.received().is_empty(),
            "first peer was empty"
        );
        first.push(unordered(1, 99));
        visit();
        assert_eq!(fixture.receiver.received(), [2]);
        visit();
        assert_eq!(fixture.receiver.received(), [2, 1]);
        registry.remove_thread();
    }
}

#[test]
fn an_idle_worker_steals_from_the_other_caches() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    let span = fixture.directory.topology().cpu_span();
    let slot = (fixture.fragment.cpu() + 3) % span;
    let victim = ControlPlaneCache::new(
        &CacheConfig::default(),
        &CloneConfig::new("victim", 0, CpuSet::from_iter([slot])),
        slot,
        false,
        &fixture.directory,
    );
    for id in 0..20 {
        victim.push(unordered(id, id + 100));
    }
    // An upstream keeps the worker cycling instead of parking.
    fixture.registry().add_handle(Source::with([]));

    wait_until("the worker to steal every frame", || victim.is_drained());
    wait_until("the stolen frames to run", || {
        fixture.receiver.received().len() == 20
    });
    victim.close();
}

#[test]
fn a_running_reset_restarts_the_policy() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    let fragment = &fixture.fragment;
    let frames = 32 * StopWatch::DEFAULT_INTERVAL.get();
    fixture
        .registry()
        .add_handle(Source::with((0..frames).map(|id| unordered(id, id + 1))));
    wait_until("a body-cost history", || fragment.body_cost_ns().is_some());

    fragment.reset(Instant::now() + PATIENCE);

    assert!(!fragment.body_cost_ns().is_some());
}

#[test]
fn cycles_size_the_next_batch_at_the_end_of_each() {
    let mut policy = DecisionTree::with_thresholds(
        crate::config::IdlePolicy::default(),
        BodyCost::new(),
        Duration::from_micros(1),
        Duration::from_micros(1),
    );
    let mut cycle = Cycle::new(0, None);
    let one = Run {
        processed: 1,
        elapsed: Duration::from_nanos(100),
    };
    cycle.complete(&one, &mut policy, 4096, None, || unreachable!("mid-batch"));
    assert_eq!((cycle.completed, cycle.batch_size), (1, 2));
    cycle.complete(&one, &mut policy, 4096, None, || 3);
    assert_eq!((cycle.completed, cycle.batch_size), (0, 4));
    assert_eq!(cycle.registered_workers, 3);
    assert_eq!(policy.service_time_ns(), 100.0);
    let many = Run {
        processed: 4,
        elapsed: Duration::from_nanos(400),
    };
    cycle.complete(&many, &mut policy, 6, None, || 5);
    assert_eq!((cycle.completed, cycle.batch_size), (0, 6));
    assert_eq!(cycle.registered_workers, 5);
}

fn metered(registry: &Arc<MetricsRegistry>) -> FragmentConfig {
    FragmentConfig::default().with_metrics("test", registry.clone())
}

#[test]
fn a_fragment_without_a_registry_has_no_meters() {
    let Some(fixture) = Fixture::single() else {
        return;
    };
    let fixture = fixture.started();
    assert!(fixture.fragment.metrics.is_none());
    assert!(fixture.fragment.metrics_registry().is_none());
    for id in 0..100 {
        fixture.edge.push_downstream(unordered(id, id + 1));
    }
    wait_until("every frame to run", || fixture.received().len() == 100);
    let mut meters = Vec::new();
    MeterSource::collect(&*fixture.fragment, &mut meters);
    MeterSource::collect(&**fixture.fragment.cache(), &mut meters);
    assert!(meters.is_empty());
}

#[test]
fn both_workers_and_their_caches_register_meters_tagged_with_core_and_cpu() {
    use crate::metrics::{
        CACHE_BACKLOG_SUFFIX, FRAMES_SUFFIX, IN_PROGRESS_SUFFIX, SERVICE_TIME_SUFFIX,
        THROUGHPUT_SUMMARY_SUFFIX, metric_name,
    };

    let Some((core, cpus)) = SMT_CORE.as_ref() else {
        return;
    };
    let registry = MetricsRegistry::new();
    let fixture = Fixture::new(&metered(&registry), *core, &cpus[..2]);
    let fragment = &fixture.fragment;
    assert!(Arc::ptr_eq(
        &fragment.metrics_registry().unwrap(),
        &registry
    ));
    // Two workers and two caches.
    assert_eq!(registry.len(), 4);

    let snapshot = registry.snapshot();
    for suffix in [
        SERVICE_TIME_SUFFIX,
        THROUGHPUT_SUMMARY_SUFFIX,
        IN_PROGRESS_SUFFIX,
        FRAMES_SUFFIX,
        CACHE_BACKLOG_SUFFIX,
        CAP_FACTOR_SUFFIX,
    ] {
        let name = metric_name("test", suffix);
        let mut tagged: Vec<_> = snapshot
            .named(&name)
            .map(|meter| (meter.core, meter.cpu))
            .collect();
        tagged.sort_unstable();
        assert_eq!(tagged, [(*core, cpus[0]), (*core, cpus[1])], "{name}");
    }
    // Six meters per worker and two per cache.
    assert_eq!(snapshot.meters().len(), 16);
    // Flows are unmeasured before the workers run.
    assert!(
        snapshot
            .service_time_flows()
            .all(|meter| meter.flow().is_none())
    );
    let frames = snapshot.get("test.execution.frames", cpus[0]).unwrap();
    assert_eq!(frames.counter(), Some(0));
    assert!(
        snapshot
            .in_progress_gauges()
            .all(|meter| meter.gauge() == Some(0.0))
    );

    // Frames queued before the workers start show as the backlog of their lanes.
    for id in 0..10 {
        fixture.edge.push_downstream(unordered(id, id));
    }
    fragment.update(&fixture.snapshot(10, 0.5));
    let snapshot = registry.snapshot();
    let backlog: f64 = snapshot
        .cache_backlog_gauges()
        .map(|meter| meter.gauge().unwrap())
        .sum();
    assert_eq!(backlog, 10.0);
    assert!(
        snapshot
            .cap_factor_summaries()
            .all(|meter| meter.summary().unwrap().count == 1)
    );

    fragment.close();
    assert!(registry.is_empty());
}

#[test]
fn running_workers_record_frames_while_snapshots_are_taken() {
    struct StopOnDrop<'a>(&'a AtomicBool);
    impl Drop for StopOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let registry = MetricsRegistry::new();
    let fixture = Fixture::new(&metered(&registry), core, &[cpu]).started();

    let stop = AtomicBool::new(false);
    let taken = AtomicU64::new(0);
    let rounds = 40u64;
    let per_round = 250u64;
    let snapshots = thread::scope(|scope| {
        let stop_reader = StopOnDrop(&stop);
        let reader = scope.spawn(|| {
            // Counts only grow, read while the worker records.
            let mut last = (0u64, 0u64);
            while !stop.load(Ordering::Acquire) {
                let snapshot = registry.snapshot();
                let read = |name| snapshot.get(name, cpu).unwrap();
                let frames = read("test.execution.frames").counter().unwrap();
                let throughput = read("test.execution.throughput").summary().unwrap().count;
                assert!(frames >= last.0 && throughput >= last.1);
                last = (frames, throughput);
                taken.fetch_add(1, Ordering::Release);
                thread::yield_now();
            }
            taken.load(Ordering::Acquire)
        });
        wait_until("reader to take its first snapshot", || {
            taken.load(Ordering::Acquire) > 0 || reader.is_finished()
        });
        if reader.is_finished() {
            return reader.join().unwrap();
        }
        for round in 0..rounds {
            for id in round * per_round..(round + 1) * per_round {
                fixture.edge.push_downstream(unordered(id, id * 2 + 1));
            }
            // The reader takes a snapshot between this round and the next.
            let seen = taken.load(Ordering::Acquire);
            wait_until("the reader to take a snapshot during the round", || {
                taken.load(Ordering::Acquire) > seen || reader.is_finished()
            });
        }
        wait_until("every frame to run", || {
            fixture.received().len() as u64 == rounds * per_round
        });
        wait_until("every frame to be counted", || {
            registry
                .snapshot()
                .get("test.execution.frames", cpu)
                .and_then(|meter| meter.counter())
                == Some(rounds * per_round)
        });
        assert!(taken.load(Ordering::Acquire) > 0);
        drop(stop_reader);
        reader.join().unwrap()
    });
    assert!(snapshots > 0);

    let snapshot = registry.snapshot();
    let frames = snapshot.get("test.execution.frames", cpu).unwrap();
    assert_eq!(frames.counter(), Some(rounds * per_round));
    // These outputs feed no executor, so no `execute` is timed.
    let service_time = snapshot
        .get("test.execution.serviceTime", cpu)
        .unwrap()
        .summary()
        .unwrap();
    assert_eq!(service_time.count, 0);
    assert!(
        snapshot
            .get("test.execution.serviceTime.flow", cpu)
            .unwrap()
            .flow()
            .is_none()
    );
    wait_until("the worker to drain", || fixture.fragment.is_drained());
    let idle = registry.snapshot();
    assert_eq!(
        idle.get("test.execution.inProgress", cpu).unwrap().gauge(),
        Some(0.0)
    );
}

#[test]
fn cycles_count_frames_and_report_the_flow_at_the_end_of_each_batch() {
    let registry = MetricsRegistry::new();
    let config = crate::metrics::MetricsConfig::default().with_registry(Some(registry));
    let metrics = ExecutionMetrics::new(&config, 1, 2).unwrap();
    let mut policy = DecisionTree::with_thresholds(
        crate::config::IdlePolicy::default(),
        BodyCost::new(),
        Duration::from_micros(1),
        Duration::from_micros(1),
    );
    let mut cycle = Cycle::new(0, Some(&metrics));
    let run = Run {
        processed: 1,
        elapsed: Duration::from_nanos(300),
    };
    let summaries = |metrics: &ExecutionMetrics| {
        let mut meters = Vec::new();
        metrics.collect(0, &mut meters);
        let count = |name: &str| {
            meters
                .iter()
                .find(|meter| meter.name.ends_with(name))
                .unwrap()
                .clone()
        };
        (
            count(".execution.frames").counter().unwrap(),
            count(".execution.serviceTime").summary().unwrap().clone(),
            count(".execution.throughput").summary().unwrap().clone(),
        )
    };
    let start = Instant::now();
    for step in 1..=12u32 {
        // The executor times each frame's execute as the worker pushes it.
        metrics.record_service_time(Duration::from_nanos(200));
        cycle.now = start + Duration::from_micros(u64::from(step) * 10);
        cycle.complete(&run, &mut policy, 4096, Some(&metrics), || 1);
    }
    let (frames, service_time, throughput) = summaries(&metrics);
    assert_eq!(frames, 12);
    // Every execute, not the cycle's elapsed time.
    assert_eq!((service_time.count, service_time.sum), (12, 2400.0));
    assert_eq!(service_time.max, 200.0);
    // Batches of 2, then as the policy sizes them: each batch end after the flow is measured
    // records a throughput sample, and none is recorded mid-batch.
    assert!(
        throughput.count > 0 && throughput.count < 12,
        "{throughput:?}"
    );
    // One frame each 10 us: 100,000 frames per second.
    assert!((throughput.max - 100_000.0).abs() < 1.0, "{throughput:?}");

    // The flow meters carry the recorders' current statistics.
    let mut meters = Vec::new();
    metrics.collect(0, &mut meters);
    let flow = |suffix: &str| {
        *meters
            .iter()
            .find(|meter| meter.name.ends_with(suffix))
            .unwrap()
            .flow()
            .unwrap()
    };
    // The service-time flow is the mean execute time of each cycle's frames.
    let service_time = flow(".execution.serviceTime.flow");
    assert_eq!((service_time.average, service_time.max), (200.0, 200.0));
    assert_eq!(service_time.standard_deviation, 0.0);
    let rate = flow(".execution.throughput.flow");
    assert!((rate.average - 100_000.0).abs() < 1.0, "{rate:?}");

    // Without metrics a cycle keeps no flow.
    assert!(Cycle::new(0, None).flow.is_none());
}

/// The cost of a cycle's bookkeeping with metrics off and on, on one thread, without the per-frame
/// body timing (which `metrics_overhead_per_frame` includes): what the worker
/// pays per productive cycle, whatever the frames.
#[test]
#[ignore = "a measurement: run with --ignored --nocapture"]
fn metrics_cost_per_cycle() {
    const CYCLES: u32 = 2_000_000;
    let registry = MetricsRegistry::new();
    let config = crate::metrics::MetricsConfig::default().with_registry(Some(registry));
    let metrics = ExecutionMetrics::new(&config, 0, 0).unwrap();
    for processed in [1, 64] {
        let mut costs = Vec::new();
        for metered in [false, true, false, true] {
            let mut policy = DecisionTree::with_thresholds(
                crate::config::IdlePolicy::default(),
                BodyCost::new(),
                Duration::from_micros(1),
                Duration::from_micros(1),
            );
            let meters = metered.then_some(&**metrics);
            let mut cycle = Cycle::new(0, meters);
            let run = Run {
                processed,
                elapsed: Duration::from_nanos(100 * processed),
            };
            let start = Instant::now();
            for _ in 0..CYCLES {
                cycle.now += Duration::from_micros(1);
                cycle.complete(&run, &mut policy, 4096, std::hint::black_box(meters), || 1);
            }
            costs.push((
                metered,
                start.elapsed().as_nanos() as f64 / f64::from(CYCLES),
            ));
        }
        let mean = |on: bool| {
            let picked: Vec<f64> = costs.iter().filter(|c| c.0 == on).map(|c| c.1).collect();
            picked.iter().sum::<f64>() / picked.len() as f64
        };
        let (off, on) = (mean(false), mean(true));
        eprintln!(
            "{processed} frames/cycle: {off:.1} ns/cycle off, {on:.1} ns/cycle on: {:+.1} ns/cycle, {:+.2} ns/frame",
            on - off,
            (on - off) / processed as f64
        );
    }
}

/// An upstream handle with nothing to give, which counts how often a worker enters it. With `key_once` set, its
/// first request issues one frame (a key a source pushes after a poll) and no request after it issues any.
#[derive(Default)]
struct Entered {
    entries: AtomicU64,
    key_once: AtomicBool,
}

impl UpstreamHandle for Entered {
    fn sequence(&self) -> u64 {
        0
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> Option<u64> {
        self.entries.fetch_add(1, Ordering::AcqRel);
        Some(0)
    }

    fn request(&self, claim: &mut Claim, _demand: u64) {
        self.entries.fetch_add(1, Ordering::AcqRel);
        if self.key_once.swap(false, Ordering::AcqRel) {
            note_routed_push(claim.owner(), true);
        }
    }

    fn is_complete(&self) -> bool {
        false
    }
}

/// A rank-2 worker whose policy says Idle (it has a body-cost history and finds the only handle
/// unproductive), cycled by the test thread. The rank-1 worker is another registered thread, held
/// parked: it is "inside a frame" and enters no handle. Returns what the test needs to cycle.
struct Sitting {
    fixture: Fixture,
    worker: Arc<ControlPlaneFragment>,
    handle: Arc<Entered>,
    policy: DecisionTree,
    cycle: Cycle,
    context: WorkerContext,
    release: mpsc::Sender<()>,
    anchor: Option<thread::JoinHandle<()>>,
}

impl Sitting {
    fn new(idle: crate::config::IdlePolicy) -> Option<Self> {
        let (core, cpus) = SMT_CORE.as_ref()?;
        let config = FragmentConfig::default().with_idle_policy(idle.clone());
        let fixture = Fixture::new(&config, *core, &cpus[..2]);
        let anchor_worker = fixture.fragment.clone();
        let worker = fixture.fragment.smt_buddy()?.clone();
        let registry = fixture.registry().clone();

        // The rank-1 worker: registered from a thread of its own, which then stays parked.
        let (release, parked) = mpsc::channel::<()>();
        let (registered, ready) = mpsc::channel::<()>();
        let anchor = {
            let (registry, cpu) = (registry.clone(), anchor_worker.cpu);
            thread::spawn(move || {
                registry.register_with(|| Some(cpu));
                registered.send(()).unwrap();
                let _ = parked.recv();
                registry.remove_thread();
            })
        };
        ready.recv().unwrap();
        registry.register_with(|| Some(worker.cpu));
        assert_eq!(registry.thread_rank(anchor_worker.cpu), Some(1));
        assert_eq!(registry.thread_rank(worker.cpu), Some(2));

        let handle = Arc::new(Entered::default());
        registry.add_handle(handle.clone());

        let mut policy = DecisionTree::with_thresholds(
            idle,
            BodyCost::new(),
            Duration::from_micros(1),
            Duration::from_micros(1),
        );
        for _ in 0..32 {
            policy.body_cost_mut().record(Duration::from_nanos(100));
        }
        assert!(policy.body_cost().has_history());
        let mut cycle = Cycle::new(0, None);
        cycle.registered_workers = 2;

        // One look at the handle shows it empty: the worker's view of it is unproductive.
        registry.with_thread_queue(|queue| queue.pull(&mut |_| {}, &mut |_| false, 1));
        assert_eq!(
            registry.with_thread_queue(|queue| queue.productive_handle_count()),
            Some(0)
        );
        assert!(policy.should_idle(0, 0, 2, Some(2)));
        handle.entries.store(0, Ordering::Release);

        let context = WorkerContext::new(&registry);
        Some(Self {
            fixture,
            worker,
            handle,
            policy,
            cycle,
            context,
            release,
            anchor: Some(anchor),
        })
    }

    fn cycle(&mut self) {
        self.worker
            .run_cycle(&mut self.policy, &mut self.cycle, &mut self.context);
    }

    fn entries(&self) -> u64 {
        self.handle.entries.load(Ordering::Acquire)
    }
}

impl Drop for Sitting {
    fn drop(&mut self) {
        let _ = self.release.send(());
        if let Some(anchor) = self.anchor.take() {
            let _ = anchor.join();
        }
        self.fixture.registry().remove_thread();
    }
}

fn quick_idle() -> crate::config::IdlePolicy {
    crate::config::IdlePolicy::fixed(
        Duration::from_micros(1),
        crate::config::IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE,
    )
    .unwrap()
}

/// With the first-ranked worker held inside a frame, a worker that sits out is the only one that
/// can enter the handles; it must not sit out for good.
#[test]
fn a_worker_that_sits_out_still_enters_a_handle() {
    let Some(mut sitting) = Sitting::new(quick_idle()) else {
        return;
    };
    let deadline = Instant::now() + Duration::from_secs(2);
    while sitting.entries() == 0 && Instant::now() < deadline {
        sitting.cycle();
    }
    assert!(
        sitting.entries() > 0,
        "an idle worker never entered the handle while the first-ranked worker was held"
    );
}

/// The participation model is intact: within the probe interval the worker still sits out.
#[test]
fn a_worker_sits_out_between_probes() {
    let idle = quick_idle().with_probe_interval(Duration::from_secs(3600));
    let Some(mut sitting) = Sitting::new(idle) else {
        return;
    };
    for _ in 0..20_000 {
        sitting.cycle();
    }
    assert_eq!(sitting.entries(), 0, "the worker sat out every cycle");
}

/// A worker on the Staged path, with a body-cost history that keeps the model from sitting it out, over a source
/// whose request issued one frame (a key) and then issues none: the one request made the handle productive in the
/// worker's view, and the next, which issues nothing, shows it empty, so the worker sits out again and does not
/// enter the handle at every cycle. Before, a request kept the view it found, and the Staged path, which never
/// pulls, never changed it: the worker yielded in a loop it never left.
#[test]
fn a_worker_on_the_staged_path_stops_entering_a_source_that_issues_nothing() {
    const INTERVAL: Duration = Duration::from_millis(50);
    const ENTRIES_PER_PROBE: u64 = 4;
    let idle = quick_idle().with_probe_interval(INTERVAL);
    let Some(mut sitting) = Sitting::new(idle.clone()) else {
        return;
    };
    // Bodies of 800 ns (a poll) against a direct threshold of 100 ns.
    sitting.policy = DecisionTree::with_thresholds(
        idle,
        BodyCost::new(),
        Duration::from_nanos(100),
        Duration::from_nanos(100),
    );
    for _ in 0..128 {
        sitting
            .policy
            .body_cost_mut()
            .record(Duration::from_nanos(800));
    }
    // With the handle productive in its view, the model keeps the worker in, on the Staged path.
    assert!(!sitting.policy.should_idle(0, 1, 2, Some(2)));
    assert_eq!(
        sitting.policy.select_path(1, 1, 2, 0),
        ExecutionPath::Staged
    );
    sitting.handle.key_once.store(true, Ordering::Release);
    let start = Instant::now();
    while start.elapsed() < 6 * INTERVAL {
        sitting.cycle();
    }
    let elapsed = start.elapsed();
    let most = (elapsed.as_nanos() / INTERVAL.as_nanos() + 1) as u64 * ENTRIES_PER_PROBE;
    let entries = sitting.entries();
    assert!(
        entries <= most,
        "the worker keeps entering a source that issues nothing: {entries} entries in {elapsed:?}"
    );
}

/// A probe is one Direct cycle (a pull of one handle, then a request of the next when the pull ran
/// nothing), and the next comes a probe interval later.
#[test]
fn a_worker_that_sits_out_probes_once_per_interval() {
    const INTERVAL: Duration = Duration::from_millis(50);
    const ENTRIES_PER_PROBE: u64 = 2;
    let Some(mut sitting) = Sitting::new(quick_idle().with_probe_interval(INTERVAL)) else {
        return;
    };
    let start = Instant::now();
    while start.elapsed() < 4 * INTERVAL {
        sitting.cycle();
    }
    let elapsed = start.elapsed();
    let most = (elapsed.as_nanos() / INTERVAL.as_nanos() + 1) as u64 * ENTRIES_PER_PROBE;
    let entries = sitting.entries();
    assert!(entries >= ENTRIES_PER_PROBE, "a probe was made: {entries}");
    assert!(
        entries <= most,
        "at most one probe per interval: {entries} in {elapsed:?}"
    );
}

/// An upstream handle with nothing to give, which counts its pulls and its requests apart.
#[derive(Default)]
struct Empty {
    pulls: AtomicU64,
    requests: AtomicU64,
}

impl UpstreamHandle for Empty {
    fn sequence(&self) -> u64 {
        0
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> Option<u64> {
        self.pulls.fetch_add(1, Ordering::AcqRel);
        Some(0)
    }

    fn request(&self, _claim: &mut Claim, _demand: u64) {
        self.requests.fetch_add(1, Ordering::AcqRel);
    }

    fn is_complete(&self) -> bool {
        false
    }
}

/// A lone worker over `count` handles with nothing to give reaches the unproductive park within a
/// bounded number of cycles, however many handles there are.
///
/// A Direct cycle that finds nothing is one pull and then one request, and each services one handle
/// when the demand is a single bucket. If the request took the handle after the one the pull took,
/// an even number of handles would split in two: the half that is only requested never reads as
/// empty and keeps its worker from parking.
#[test]
fn a_worker_over_idle_handles_reaches_the_unproductive_park_whatever_their_number() {
    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    for count in 1..=8_usize {
        let idle = quick_idle().with_unproductive_park(Duration::from_nanos(1));
        let config = FragmentConfig::default().with_idle_policy(idle.clone());
        let fixture = Fixture::new(&config, core, &[cpu]);
        let registry = fixture.registry().clone();
        registry.register_with(|| Some(fixture.fragment.cpu));
        let handles: Vec<Arc<Empty>> = (0..count).map(|_| Arc::new(Empty::default())).collect();
        for handle in &handles {
            registry.add_handle(handle.clone());
        }
        let mut policy = DecisionTree::with_thresholds(
            idle,
            BodyCost::new(),
            Duration::from_micros(1),
            Duration::from_micros(1),
        );
        let mut cycle = Cycle::new(0, None);
        cycle.registered_workers = 1;
        let mut context = WorkerContext::new(&registry);

        // The bound: one cycle per handle services each handle once, a second round makes sure.
        let bound = 2 * count;
        let mut parked_at = None;
        for index in 1..=bound {
            fixture
                .fragment
                .run_cycle(&mut policy, &mut cycle, &mut context);
            let productive = registry
                .with_thread_queue(|queue| queue.productive_handle_count())
                .unwrap();
            if productive == 0 {
                parked_at = Some(index);
                break;
            }
        }
        assert!(
            parked_at.is_some(),
            "{count} idle handles: still productive after {bound} cycles"
        );
        for (index, handle) in handles.iter().enumerate() {
            assert!(
                handle.pulls.load(Ordering::Acquire) > 0,
                "{count} idle handles: handle {index} was never pulled"
            );
            assert!(
                handle.requests.load(Ordering::Acquire) > 0,
                "{count} idle handles: handle {index} was never requested"
            );
        }
        registry.remove_thread();
    }
}

#[test]
fn deep_idle_action_transitions_and_resets_deterministically() {
    let base = Instant::now();

    // Disabled never deep-idles or sets idle_since regardless of rank or elapsed time.
    let mut cycle = Cycle::new(0, None);
    cycle.now = base;
    assert_eq!(
        cycle.deep_idle_action(DeepIdlePolicy::Disabled, 4, Some(2)),
        DeepIdleAction::Normal
    );
    cycle.now = base + Duration::from_secs(60);
    assert_eq!(
        cycle.deep_idle_action(DeepIdlePolicy::Disabled, 4, Some(2)),
        DeepIdleAction::Normal
    );
    assert!(cycle.idle_since.is_none());

    // Timed transitions after `after` for both primary and non-primary workers and resets on
    // processed work or wake (`note_active`).
    let timed = DeepIdlePolicy::Timed {
        after: Duration::from_millis(10),
        park: Duration::from_millis(25),
    };
    for (registered, rank) in [(1, Some(1)), (4, Some(1)), (4, Some(2)), (4, None)] {
        let mut cycle = Cycle::new(0, None);
        cycle.now = base;
        assert_eq!(
            cycle.deep_idle_action(timed, registered, rank),
            DeepIdleAction::Normal
        );
        cycle.now = base + Duration::from_millis(9);
        assert_eq!(
            cycle.deep_idle_action(timed, registered, rank),
            DeepIdleAction::Normal
        );
        cycle.now = base + Duration::from_millis(10);
        assert_eq!(
            cycle.deep_idle_action(timed, registered, rank),
            DeepIdleAction::TimedPark(Duration::from_millis(25))
        );
        cycle.note_active();
        assert!(cycle.idle_since.is_none());
        cycle.now = base + Duration::from_millis(15);
        assert_eq!(
            cycle.deep_idle_action(timed, registered, rank),
            DeepIdleAction::Normal
        );
        cycle.now = base + Duration::from_millis(25);
        assert_eq!(
            cycle.deep_idle_action(timed, registered, rank),
            DeepIdleAction::TimedPark(Duration::from_millis(25))
        );
    }

    // Timed with zero `after` transitions immediately on the first empty cycle.
    let immediate_timed = DeepIdlePolicy::Timed {
        after: Duration::ZERO,
        park: Duration::from_secs(1),
    };
    let mut cycle = Cycle::new(0, None);
    cycle.now = base;
    assert_eq!(
        cycle.deep_idle_action(immediate_timed, 1, Some(1)),
        DeepIdleAction::TimedPark(Duration::from_secs(1))
    );

    // ExternalWake keeps primary workers (rank <= 1, rank None, or registered <= 1) on normal idle
    // and parks non-primary workers (rank > 1 with registered > 1) after `after`.
    let external = DeepIdlePolicy::ExternalWake {
        after: Duration::from_millis(5),
    };
    for (registered, rank) in [
        (0, Some(2)),
        (1, Some(2)),
        (1, Some(1)),
        (4, Some(1)),
        (4, None),
    ] {
        let mut cycle = Cycle::new(0, None);
        cycle.now = base;
        assert_eq!(
            cycle.deep_idle_action(external, registered, rank),
            DeepIdleAction::Normal
        );
        cycle.now = base + Duration::from_secs(60);
        assert_eq!(
            cycle.deep_idle_action(external, registered, rank),
            DeepIdleAction::Normal
        );
        assert!(cycle.idle_since.is_none());
    }

    let mut non_primary = Cycle::new(0, None);
    non_primary.now = base;
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(2)),
        DeepIdleAction::Normal
    );
    non_primary.now = base + Duration::from_millis(4);
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(2)),
        DeepIdleAction::Normal
    );
    non_primary.now = base + Duration::from_millis(5);
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(2)),
        DeepIdleAction::ExternalPark
    );
    non_primary.note_active();
    assert!(non_primary.idle_since.is_none());
    non_primary.now = base + Duration::from_millis(6);
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(2)),
        DeepIdleAction::Normal
    );
    // Becoming primary clears any in-progress idle timer.
    non_primary.now = base + Duration::from_millis(9);
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(1)),
        DeepIdleAction::Normal
    );
    assert!(non_primary.idle_since.is_none());
    // Returning to non-primary starts a fresh `after` interval.
    non_primary.now = base + Duration::from_millis(10);
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(2)),
        DeepIdleAction::Normal
    );
    non_primary.now = base + Duration::from_millis(15);
    assert_eq!(
        non_primary.deep_idle_action(external, 2, Some(2)),
        DeepIdleAction::ExternalPark
    );
}

#[test]
fn external_wake_fragment_resumes_as_primary_when_rank_one_unregisters() {
    use crate::config::IdlePolicy;
    use crate::flow_control::{LatticeVertex, Router};
    use crate::frames::RunnableFrame;
    use crate::impls::DefaultExecutor;
    use crate::ingest::{IngestSink, QueueIngestSink};

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _turn = pinned_turn();

    let topology = Topology::system().clone();
    let other_cpu = if cpu == 0 { 1 } else { 0 };
    let span = topology.cpu_span().max(other_cpu + 1);
    let p_cpus: CpuSet = [other_cpu].into_iter().collect();
    let registry = UpstreamRegistry::with_topology(span, p_cpus);
    let directory = CacheDirectory::new(Arc::clone(&registry), topology);

    // Register the calling thread as the rank-1 primary worker before starting the fragment.
    registry.register_with(|| Some(other_cpu));
    assert_eq!(registry.thread_rank(other_cpu), Some(1));

    let config = FragmentConfig::default().with_idle_policy(IdlePolicy::default().with_deep_idle(
        DeepIdlePolicy::ExternalWake {
            after: Duration::ZERO,
        },
    ));
    let clone = CloneConfig::new("promote-primary", core, [cpu].into_iter().collect())
        .with_cache_directory(directory);
    let fragment = ControlPlaneFragment::new(&config, &clone).unwrap();
    struct CloseGuard {
        fragment: Arc<ControlPlaneFragment>,
        registry: Arc<UpstreamRegistry>,
    }
    impl Drop for CloseGuard {
        fn drop(&mut self) {
            self.registry.remove_thread();
            self.fragment.close();
            self.fragment.await_executors(HANG_GUARD);
        }
    }
    let _guard = CloseGuard {
        fragment: Arc::clone(&fragment),
        registry: Arc::clone(&registry),
    };

    let vertex = LatticeVertex::with_router(&registry, "promote-vertex", 1, Router::ByHash, None);
    let edge = LatticeEdge::new(&registry, vertex.edge().drain_flag().clone());
    fragment.clone().input_edge(Arc::clone(&edge));
    vertex.set_drain(true);
    assert!(vertex.set_downstream_mapping(&[0], &[Some(edge as Arc<dyn LatticeNode>)]));
    vertex.set_drain(false);
    Arc::new(DefaultExecutor::new()).input(fragment.output().unwrap());

    fragment.start();
    wait_until("external-wake fragment to get ready", || fragment.ready());
    assert_eq!(registry.thread_rank(cpu), Some(2));

    // Attach a sink and offer a frame while the rank-1 primary unregisters; no explicit wake call
    // is made. Unregistering the primary must promote the fragment to rank 1 and wake it so the
    // frame runs.
    let sink = QueueIngestSink::new();
    let _interceptor = vertex.ingest(sink.delegate()).unwrap();
    let (done_tx, done_rx) = mpsc::channel();
    let mut work = RunnableFrame::new(
        42,
        Arc::new(move || {
            let _ = done_tx.send(42u64);
        }),
    );
    work.header_mut().randomize_hash(99);
    assert!(sink.offer(work.into_box()).is_ok());

    registry.remove_thread();
    assert_eq!(registry.thread_rank(cpu), Some(1));

    let executed = done_rx
        .recv_timeout(HANG_GUARD)
        .expect("promoted fragment did not wake and execute frame after primary unregistered");
    assert_eq!(executed, 42);
    sink.complete_gracefully();
    vertex.close();
}

#[test]
fn upstream_pull_keeps_fragment_undrained_while_executing() {
    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _turn = pinned_turn();

    let directory = directory();
    let registry = directory.registry().clone();
    let config = FragmentConfig::default();
    let clone = CloneConfig::new("pull-drain", core, [cpu].into_iter().collect())
        .with_cache_directory(directory);
    let fragment = ControlPlaneFragment::new(&config, &clone).unwrap();

    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();
    let (done_tx, done_rx) = mpsc::channel();

    struct GatedReceiver {
        entered: mpsc::Sender<u64>,
        release: Mutex<mpsc::Receiver<()>>,
        done: mpsc::Sender<u64>,
    }
    impl LatticeTerminal for GatedReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for GatedReceiver {
        fn push(&self, frame: FrameBox) {
            let id = frame.header().id_hash();
            let _ = self.entered.send(id);
            let _ = lock(&self.release).recv_timeout(HANG_GUARD);
            let _ = self.done.send(id);
        }
        fn on_complete(&self) {}
        fn on_error(&self, _error: Failure) {}
    }

    struct Cleanup {
        fragment: Arc<ControlPlaneFragment>,
        release: mpsc::Sender<()>,
    }
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = self.release.send(());
            self.fragment.close();
            self.fragment.await_executors(HANG_GUARD);
        }
    }

    fragment
        .output()
        .unwrap()
        .add_downstream(Arc::new(GatedReceiver {
            entered: entered_tx,
            release: Mutex::new(release_rx),
            done: done_tx,
        }));
    let _cleanup = Cleanup {
        fragment: Arc::clone(&fragment),
        release: release_tx.clone(),
    };

    fragment.start();
    let ready_deadline = Instant::now() + HANG_GUARD;
    while !fragment.ready() {
        assert!(
            Instant::now() < ready_deadline,
            "timed out waiting for fragment worker to become ready"
        );
        thread::yield_now();
    }

    let source = Source::with([unordered(7, 100)]);
    registry.add_handle(source);

    let entered = entered_rx
        .recv_timeout(HANG_GUARD)
        .expect("worker did not pull unordered frame directly");
    assert_eq!(entered, 7);
    assert!(
        fragment.cache().is_drained(),
        "direct upstream pull must bypass the cache"
    );
    assert_eq!(fragment.in_progress.load(Ordering::Acquire), 1);
    assert!(
        !fragment.is_drained(),
        "fragment must report undrained while executing a directly pulled frame"
    );

    release_tx.send(()).unwrap();
    let finished = done_rx
        .recv_timeout(HANG_GUARD)
        .expect("directly pulled frame did not finish after release");
    assert_eq!(finished, 7);

    let drain_deadline = Instant::now() + HANG_GUARD;
    while !fragment.is_drained() {
        assert!(
            Instant::now() < drain_deadline,
            "timed out waiting for fragment to drain after pulled frame finished"
        );
        thread::yield_now();
    }
    assert_eq!(fragment.in_progress.load(Ordering::Acquire), 0);
    assert!(fragment.cache().is_drained());
}

#[test]
fn request_on_ordered_frame_keeps_fragment_undrained_before_and_during_execution() {
    use std::num::NonZeroU64;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some((core, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _turn = pinned_turn();

    struct OrderedRequestSource {
        frames: Mutex<VecDeque<FrameBox>>,
        edge: Arc<LatticeEdge>,
    }
    impl UpstreamHandle for OrderedRequestSource {
        fn sequence(&self) -> u64 {
            0
        }
        fn pull(
            &self,
            _claim: &mut Claim,
            consumer: &mut dyn FnMut(FrameBox),
            stop: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> Option<u64> {
            let mut pulled = 0;
            while pulled < demand {
                let next = {
                    let mut frames = lock(&self.frames);
                    match frames.front() {
                        Some(frame) if !stop(frame) => frames.pop_front(),
                        _ => None,
                    }
                };
                let Some(frame) = next else {
                    break;
                };
                consumer(frame);
                pulled += 1;
            }
            Some(pulled)
        }
        fn request(&self, _claim: &mut Claim, demand: u64) {
            let mut batch = Vec::new();
            {
                let mut frames = lock(&self.frames);
                while (batch.len() as u64) < demand {
                    let Some(frame) = frames.pop_front() else {
                        break;
                    };
                    batch.push(frame);
                }
            }
            for frame in batch {
                self.edge.push(frame);
            }
        }
        fn is_complete(&self) -> bool {
            false
        }
    }

    struct ObserveReceiver {
        fragment: Arc<ControlPlaneFragment>,
        observations: Mutex<Vec<(u64, bool, u64, u64)>>,
    }
    impl LatticeTerminal for ObserveReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for ObserveReceiver {
        fn push(&self, frame: FrameBox) {
            lock(&self.observations).push((
                frame.header().id_hash(),
                self.fragment.is_drained(),
                self.fragment.in_progress.load(Ordering::Acquire),
                self.fragment.cache().local_cache_count(),
            ));
        }
        fn on_complete(&self) {}
        fn on_error(&self, _error: Failure) {}
    }

    for poll_mode in [false, true] {
        let directory = directory();
        let registry = directory.registry().clone();
        let mut config = FragmentConfig::default();
        if poll_mode {
            config = config
                .with_max_batch_size(NonZeroU64::new(FragmentConfig::POLL_MODE_MAX_BATCH).unwrap());
        }
        let clone = CloneConfig::new("request-drain", core, [cpu].into_iter().collect())
            .with_cache_directory(directory);
        let fragment = ControlPlaneFragment::new(&config, &clone).unwrap();
        let edge = LatticeEdge::new(&registry, Default::default());
        fragment.clone().input_edge(Arc::clone(&edge));

        let observer = Arc::new(ObserveReceiver {
            fragment: Arc::clone(&fragment),
            observations: Mutex::new(Vec::new()),
        });
        fragment.output().unwrap().add_downstream(observer.clone());

        struct ThreadCleanup {
            registry: Arc<UpstreamRegistry>,
            fragment: Arc<ControlPlaneFragment>,
        }
        impl Drop for ThreadCleanup {
            fn drop(&mut self) {
                self.registry.remove_thread();
                self.fragment.close();
                self.fragment.await_executors(HANG_GUARD);
            }
        }
        registry.register_with(|| Some(fragment.cpu));
        let _cleanup = ThreadCleanup {
            registry: Arc::clone(&registry),
            fragment: Arc::clone(&fragment),
        };

        let source = Arc::new(OrderedRequestSource {
            frames: Mutex::new(VecDeque::from([frame(42)])),
            edge,
        });
        registry.add_handle(source);

        let mut policy = DecisionTree::with_thresholds(
            quick_idle(),
            BodyCost::new(),
            Duration::from_micros(1),
            Duration::from_micros(1),
        );
        let mut cycle = Cycle::new(0, None);
        cycle.registered_workers = 1;
        let mut context = WorkerContext::new(&registry);

        // Cycle 1: upstream_pull_on stops on the ordered frame, then request_on pushes it into
        // the cache while in_progress == 0. The fragment must already report undrained.
        fragment.run_cycle(&mut policy, &mut cycle, &mut context);
        assert_eq!(fragment.in_progress.load(Ordering::Acquire), 0);
        assert_eq!(fragment.cache().local_cache_count(), 1);
        assert!(!fragment.cache().is_drained());
        assert!(
            !fragment.is_drained(),
            "fragment must report undrained after request_on stages an ordered frame (poll_mode={poll_mode})"
        );
        assert!(lock(&observer.observations).is_empty());

        // Cycle 2: the cached ordered frame executes inside timed(); is_drained must stay false
        // while executing and return to true once execution finishes.
        fragment.run_cycle(&mut policy, &mut cycle, &mut context);
        let observed = lock(&observer.observations).clone();
        assert_eq!(observed, [(42, false, 1, 1)]);
        assert_eq!(fragment.in_progress.load(Ordering::Acquire), 0);
        assert_eq!(fragment.cache().local_cache_count(), 0);
        assert!(fragment.cache().is_drained());
        assert!(fragment.is_drained());
    }
}

#[test]
fn work_steal_polled_keeps_victim_and_shard_undrained_during_sequential_scan() {
    use crate::control_plane::ControlPlaneShard;
    use euhedral_hardware_utils::topology::EffectiveSocketTopology;
    use std::num::NonZeroU64;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let two_cpus = if let Some((_, cpus)) = SMT_CORE.as_ref() {
        Some([cpus[0], cpus[1]])
    } else {
        let allowed = affinity::base_mask();
        let mut found = Vec::new();
        for core in Topology::system().core_infos().iter().rev() {
            for cpu in core.cpus.iter() {
                if allowed.contains(cpu) {
                    found.push(cpu);
                    if found.len() == 2 {
                        break;
                    }
                }
            }
            if found.len() == 2 {
                break;
            }
        }
        (found.len() == 2).then(|| [found[0], found[1]])
    };
    let Some([cpu_thief, cpu_victim]) = two_cpus else {
        return;
    };
    let _turn = pinned_turn();

    type DrainHook = Box<dyn FnOnce() + Send>;

    struct PolledShardClone {
        inner: Arc<ControlPlaneFragment>,
        after_drained: Mutex<Option<DrainHook>>,
    }

    impl CloneableObject for PolledShardClone {
        fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
            self.inner.clone_object(config)
        }
        fn start(&self) {}
        fn is_started(&self) -> bool {
            true
        }
        fn ready(&self) -> bool {
            true
        }
        fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
            self.inner.clone().input_edge(edge);
        }
        fn is_drained(&self) -> bool {
            let drained = self.inner.is_drained();
            if drained && let Some(hook) = lock(&self.after_drained).take() {
                hook();
            }
            drained
        }
        fn set_drain_mode(&self, drain: bool) {
            self.inner.set_drain_mode(drain);
        }
        fn reset(&self, deadline: Instant) -> u64 {
            self.inner.reset(deadline)
        }
        fn core(&self) -> Option<usize> {
            self.inner.core()
        }
        fn close(&self) {
            self.inner.close();
        }
    }

    struct PolledTemplate {
        config: FragmentConfig,
        clones: Mutex<Vec<(usize, Arc<PolledShardClone>)>>,
    }

    impl CloneableObject for PolledTemplate {
        fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
            let inner = ControlPlaneFragment::new(&self.config, config).unwrap();
            let wrapped = Arc::new(PolledShardClone {
                inner,
                after_drained: Mutex::new(None),
            });
            lock(&self.clones).push((config.core_id(), Arc::clone(&wrapped)));
            wrapped
        }
        fn start(&self) {}
        fn is_started(&self) -> bool {
            true
        }
        fn ready(&self) -> bool {
            true
        }
        fn is_drained(&self) -> bool {
            true
        }
        fn close(&self) {}
    }

    struct GatedReceiver {
        entered: mpsc::Sender<u64>,
        release: Mutex<mpsc::Receiver<()>>,
        done: mpsc::Sender<u64>,
    }
    impl LatticeTerminal for GatedReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for GatedReceiver {
        fn push(&self, frame: FrameBox) {
            let id = frame.header().id_hash();
            let _ = self.entered.send(id);
            let _ = lock(&self.release).recv_timeout(HANG_GUARD);
            let _ = self.done.send(id);
        }
        fn on_complete(&self) {}
        fn on_error(&self, _error: Failure) {}
    }

    let directory = directory();
    let registry = directory.registry().clone();
    let fragment_config = FragmentConfig::default()
        .with_max_batch_size(NonZeroU64::new(FragmentConfig::POLL_MODE_MAX_BATCH).unwrap())
        .with_smt_enabled(false);
    assert!(fragment_config.polls());

    let template = Arc::new(PolledTemplate {
        config: fragment_config,
        clones: Mutex::new(Vec::new()),
    });
    let shard = ControlPlaneShard::new(
        &directory,
        0,
        "poll-drain-shard",
        template.clone(),
        HANG_GUARD,
        2,
    );
    let upstream = LatticeEdge::new(&registry, Default::default());
    let topo = EffectiveSocketTopology {
        version: 1,
        socket_id: 0,
        effective_cores: [0, 1].into_iter().collect(),
        effective_cpus: [cpu_thief, cpu_victim].into_iter().collect(),
        effective_core_to_cpu: vec![
            Some([cpu_thief].into_iter().collect()),
            Some([cpu_victim].into_iter().collect()),
        ],
    };
    shard.start(None, &topo, upstream);
    assert!(!shard.is_rebalancing());
    assert_eq!(shard.active_cores(), 2);

    let clones = lock(&template.clones).clone();
    let thief_clone = clones
        .iter()
        .find(|(core, _)| *core == 0)
        .map(|(_, clone)| Arc::clone(clone))
        .expect("thief clone on core 0");
    let victim_clone = clones
        .iter()
        .find(|(core, _)| *core == 1)
        .map(|(_, clone)| Arc::clone(clone))
        .expect("victim clone on core 1");
    let thief = Arc::clone(&thief_clone.inner);
    let victim = Arc::clone(&victim_clone.inner);

    struct ShardCleanup {
        shard: Arc<ControlPlaneShard>,
        thief: Arc<ControlPlaneFragment>,
        victim: Arc<ControlPlaneFragment>,
    }
    impl Drop for ShardCleanup {
        fn drop(&mut self) {
            self.shard.close();
            self.thief.await_executors(HANG_GUARD);
            self.victim.await_executors(HANG_GUARD);
        }
    }
    let _shard_cleanup = ShardCleanup {
        shard: Arc::clone(&shard),
        thief: Arc::clone(&thief),
        victim: Arc::clone(&victim),
    };

    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();
    let (done_tx, done_rx) = mpsc::channel();
    thief
        .output()
        .unwrap()
        .add_downstream(Arc::new(GatedReceiver {
            entered: entered_tx,
            release: Mutex::new(release_rx),
            done: done_tx,
        }));

    victim.cache().push(unordered(77, 100));
    assert!(thief.is_drained());
    assert_eq!(victim.cache().local_cache_count(), 1);
    assert!(!victim.is_drained());

    let (ready_tx, ready_rx) = mpsc::channel();
    let (steal_go_tx, steal_go_rx) = mpsc::channel::<bool>();

    let hook_go = steal_go_tx.clone();
    *lock(&thief_clone.after_drained) = Some(Box::new(move || {
        hook_go.send(true).unwrap();
        let stolen_id = entered_rx
            .recv_timeout(HANG_GUARD)
            .expect("polled thief did not steal victim frame and enter consume");
        assert_eq!(stolen_id, 77);
    }));

    struct GateGuard {
        steal_go: mpsc::Sender<bool>,
        release: mpsc::Sender<()>,
    }
    impl Drop for GateGuard {
        fn drop(&mut self) {
            let _ = self.steal_go.send(false);
            let _ = self.release.send(());
        }
    }

    thread::scope(|scope| {
        let _gate_guard = GateGuard {
            steal_go: steal_go_tx,
            release: release_tx.clone(),
        };
        let registry_ref = &registry;
        let thief_ref = &thief;
        let victim_cpu = victim.cpu();

        let stealer = scope.spawn(move || {
            struct ThreadUnregister<'a>(&'a UpstreamRegistry);
            impl Drop for ThreadUnregister<'_> {
                fn drop(&mut self) {
                    self.0.remove_thread();
                }
            }

            registry_ref.register_with(|| Some(thief_ref.cpu()));
            let _unregister = ThreadUnregister(registry_ref);
            registry_ref.add_handle(Arc::new(Empty::default()));

            let mut policy = DecisionTree::with_thresholds(
                quick_idle(),
                BodyCost::new(),
                Duration::from_micros(1),
                Duration::from_micros(1),
            );
            let mut cycle = Cycle::new(victim_cpu, None);
            cycle.registered_workers = 1;
            let mut context = WorkerContext::new(registry_ref);

            ready_tx.send(()).unwrap();
            if steal_go_rx.recv_timeout(HANG_GUARD) != Ok(true) {
                return;
            }
            thief_ref.run_cycle(&mut policy, &mut cycle, &mut context);
        });

        ready_rx
            .recv_timeout(HANG_GUARD)
            .expect("thief worker thread did not register");

        // shard.is_drained() checks core 0 (thief) first, sees true, then the hook triggers the
        // thief's polled work-steal cycle so core 0 steals frame 77 from core 1 (victim) and blocks
        // inside consume before shard.is_drained() checks core 1.
        let drained_during_steal = shard.is_drained();
        assert!(
            !drained_during_steal,
            "shard must stay undrained when a polled stealer takes a victim's frame mid-scan"
        );
        assert!(
            !victim.is_drained(),
            "victim must stay undrained while polled thief executes stolen frame"
        );
        assert_eq!(victim.cache().local_cache_count(), 1);
        assert!(
            !thief.is_drained(),
            "thief must report undrained while executing stolen frame"
        );

        release_tx.send(()).unwrap();
        let finished = done_rx
            .recv_timeout(HANG_GUARD)
            .expect("stolen frame did not finish after release");
        assert_eq!(finished, 77);
        stealer.join().unwrap();
    });

    assert!(victim.is_drained());
    assert_eq!(victim.cache().local_cache_count(), 0);
    assert!(thief.is_drained());
    assert!(shard.is_drained());
}
