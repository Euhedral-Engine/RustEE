use super::*;
use crate::control_plane::PlacementPicker;
use crate::control_plane::testing::TestClone;
use crate::flow_control::testing::{
    DelegatingWrapper, Fates, LifecycleCounts, LifecycleFrame, Tracked, frame,
};
use crate::flow_control::{LatticeHotSource, RoutingPolicy};
use euhedral_hardware_utils::monitor::HardwareUtilizationParts;
#[cfg(debug_assertions)]
use euhedral_hardware_utils::monitor::ResourceMonitor;
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hardware_utils::topology::source::{CoreKind, LogicalCpu, TopologyInput, normalize};
use euhedral_hardware_utils::util::CpuSet;
#[allow(clippy::disallowed_types, reason = "test fixture")]
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;

impl UpdateGate {
    fn is_resetting(&self) -> bool {
        self.state.load(Ordering::Acquire) & GATE_RESETTING_BIT != 0
    }
}

/// Two sockets of two cores each; core `c` has CPUs `2c` and `2c + 1` and sits on socket `c / 2`.
fn two_sockets() -> euhedral_hardware_utils::topology::Topology {
    let cpus = (0..8)
        .map(|cpu| LogicalCpu {
            id: cpu,
            socket_key: format!("linux:package:{:010}", cpu / 4),
            die_key: "linux:die:0000000000".to_string(),
            core_key: format!("linux:core:{:010}", cpu / 2),
            kind: CoreKind::Unknown,
        })
        .collect();
    normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus,
        caches: Vec::new(),
    })
    .unwrap()
}

const ALL: [usize; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
const SOCKET_0: [usize; 4] = [0, 1, 2, 3];

fn utilization(cpus: &[usize], quota_cpus: f64) -> Arc<HardwareUtilization> {
    Arc::new(HardwareUtilization::new(HardwareUtilizationParts {
        quota_cpus,
        global_effective_cpus: cpus.iter().copied().collect(),
        ..Default::default()
    }))
}

/// Publishes the utilizations a test hands it, on the test's thread.
#[derive(Default)]
struct ManualSource {
    latest: Mutex<Option<Arc<HardwareUtilization>>>,
    listeners: Mutex<Vec<UtilizationListener>>,
    starts: AtomicUsize,
    closed: AtomicBool,
}

impl ManualSource {
    /// Makes `utilization` the latest, without publishing it.
    fn set(&self, utilization: Arc<HardwareUtilization>) {
        *self.latest.lock().unwrap() = Some(utilization);
    }

    /// Makes `utilization` the latest and publishes it if started.
    fn publish(&self, utilization: Arc<HardwareUtilization>) {
        self.set(utilization.clone());
        if self.starts.load(Ordering::SeqCst) > 0 && !self.closed.load(Ordering::SeqCst) {
            for listener in self.listeners.lock().unwrap().iter() {
                listener(&utilization);
            }
        }
    }
}

impl UtilizationSource for ManualSource {
    fn utilization(&self) -> Option<Arc<HardwareUtilization>> {
        self.latest.lock().unwrap().clone()
    }

    fn subscribe(&self, listener: UtilizationListener) {
        self.listeners.lock().unwrap().push(listener);
    }

    fn start(&self) -> Result<(), MonitorError> {
        self.starts.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn close(&self) {
        self.closed.store(true, Ordering::SeqCst);
    }
}

fn eventually(what: &str, condition: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !condition() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::sleep(Duration::from_millis(1));
    }
}

struct Fixture {
    source: Arc<ManualSource>,
    template: Arc<TestClone>,
    lattice: Arc<ControlPlaneLattice>,
}

impl Fixture {
    fn new(allowed: &[usize], configure: impl FnOnce(&mut LatticeConfig)) -> Self {
        let source = Arc::new(ManualSource::default());
        let template = TestClone::template();
        let mut config = LatticeConfig::new(template.clone());
        config.name = "lattice".into();
        config.shard_name = "shard".into();
        config.startup_timeout = Duration::from_secs(10);
        config.shutdown_timeout = Duration::from_secs(10);
        configure(&mut config);
        let mapper = Arc::new(TopologyMapper::with_topology(
            two_sockets(),
            &allowed.iter().copied().collect(),
        ));
        let lattice = ControlPlaneLattice::with_source(config, mapper, source.clone());
        Self {
            source,
            template,
            lattice,
        }
    }

    /// A started lattice over both sockets, with `cpus` effective.
    fn started(cpus: &[usize]) -> Self {
        let fixture = Self::new(&ALL, |_| {});
        fixture.source.set(utilization(cpus, cpus.len() as f64));
        fixture.lattice.start().unwrap();
        fixture
    }

    fn publish(&self, cpus: &[usize]) {
        self.source.publish(utilization(cpus, cpus.len() as f64));
        self.settle();
    }

    fn settle(&self) {
        eventually("the rebalance", || {
            !self.lattice.is_rebalancing()
                && self
                    .lattice
                    .shards
                    .iter()
                    .all(|shard| !shard.is_rebalancing())
        });
    }

    /// The latest clone spawned on `core`.
    fn clone_on(&self, core: usize) -> Arc<TestClone> {
        self.template
            .spawned()
            .into_iter()
            .rev()
            .find(|clone| clone.config().core_id() == core)
            .expect("a clone was spawned on the core")
    }

    fn received_on(&self, cores: &[usize]) -> Vec<u64> {
        let mut received: Vec<u64> = cores
            .iter()
            .flat_map(|&core| self.clone_on(core).receiver.received())
            .collect();
        received.sort_unstable();
        received
    }

    fn push(&self, frame: FrameBox) {
        self.lattice.controller.push(frame);
    }

    fn drained(&self) -> bool {
        self.lattice
            .controller
            .edge()
            .drain_flag()
            .load(Ordering::SeqCst)
    }
}

fn from_socket(id: u64, policy: RoutingPolicy, socket: usize) -> FrameBox {
    let mut frame = frame(id);
    let header = frame.header_mut();
    header.set_routing_policy(policy);
    header.set_origin(Some(CpuInfo {
        cpu: 4 * socket,
        core: 2 * socket,
        socket,
    }));
    frame
}

fn hashed(id: u64, routing_hash: u64) -> FrameBox {
    let mut frame = frame(id);
    frame.header_mut().set_routing_hash(routing_hash);
    frame
}

#[test]
fn the_test_topology_numbers_cores_by_cpu_pairs() {
    let topology = two_sockets();
    assert_eq!(topology.socket_count(), 2);
    assert_eq!(topology.core_count(), 4);
    for cpu in ALL {
        let info = topology.cpu_info(cpu).unwrap();
        assert_eq!((info.core, info.socket), (cpu / 2, cpu / 4));
    }
}

#[test]
fn start_places_a_clone_on_every_effective_core() {
    let fixture = Fixture::started(&ALL);
    let lattice = &fixture.lattice;

    assert_eq!(lattice.active_workers(), 4);
    assert!(lattice.shards.iter().all(|shard| shard.is_started()));
    for core in 0..4 {
        let clone = fixture.clone_on(core);
        assert_eq!(
            clone.config().shard_name(),
            format!("lattice-shard-{}", core / 2)
        );
        assert_eq!(
            clone.config().effective_cpus(),
            &CpuSet::range(2 * core, 2 * core + 2)
        );
        assert_eq!(clone.updates(), [core]);
    }
    let directory = fixture
        .clone_on(0)
        .config()
        .cache_directory()
        .unwrap()
        .clone();
    for core in 0..4 {
        let clone = fixture.clone_on(core);
        assert!(Arc::ptr_eq(
            clone.config().cache_directory().unwrap(),
            &directory
        ));
        assert!(Arc::ptr_eq(clone.edge().registry(), directory.registry()));
    }
    assert_eq!(directory.topology().socket_count(), 2);
    assert_eq!(fixture.source.starts.load(Ordering::SeqCst), 1);
    assert!(!fixture.drained());
    assert!(lattice.is_drained());
    assert_eq!(lattice.name(), "lattice");
    assert_eq!(lattice.shards[1].name(), "lattice-shard-1");

    lattice.start().unwrap();
    assert_eq!(fixture.template.spawned().len(), 4);
    assert_eq!(fixture.source.starts.load(Ordering::SeqCst), 1);
}

#[test]
fn a_blank_name_becomes_the_type_name() {
    let fixture = Fixture::new(&ALL, |config| config.name = " ".into());
    assert_eq!(fixture.lattice.name(), "ControlPlaneLattice");
    assert_eq!(fixture.lattice.config().shard_name, "shard");
}

#[test]
fn frames_route_to_their_origin_socket_or_by_hash() {
    let fixture = Fixture::started(&ALL);
    fixture.push(from_socket(1, RoutingPolicy::SocketLocal, 1));
    fixture.push(from_socket(2, RoutingPolicy::CacheLocal, 1));
    fixture.push(from_socket(3, RoutingPolicy::SocketLocal, 0));
    // Hash routing: the upper half of the hash space goes to the second socket.
    fixture.push(hashed(4, 0));
    fixture.push(hashed(5, u64::MAX));
    let mut anywhere = from_socket(6, RoutingPolicy::Anywhere, 0);
    anywhere.header_mut().set_routing_hash(u64::MAX);
    fixture.push(anywhere);

    assert_eq!(fixture.received_on(&[0, 1]), [3, 4]);
    assert_eq!(fixture.received_on(&[2, 3]), [1, 2, 5, 6]);
}

#[test]
fn quota_is_split_by_effective_cpus() {
    let fixture = Fixture::new(&ALL, |_| {});
    // Socket 0 has three effective CPUs, socket 1 two: five CPUs share a quota of five.
    fixture.source.set(utilization(&[0, 1, 2, 4, 5], 5.0));
    fixture.lattice.start().unwrap();

    assert_eq!(*fixture.clone_on(0).quotas.lock().unwrap(), [1.5]);
    assert_eq!(*fixture.clone_on(1).quotas.lock().unwrap(), [1.5]);
    assert_eq!(*fixture.clone_on(2).quotas.lock().unwrap(), [2.0]);
}

#[test]
fn a_socket_with_every_cpu_disallowed_neither_blocks_startup_nor_takes_frames() {
    let fixture = Fixture::new(&SOCKET_0, |config| {
        config.startup_timeout = Duration::from_secs(5);
    });
    fixture.source.set(utilization(&ALL, 8.0));

    fixture.lattice.start().unwrap();

    let lattice = &fixture.lattice;
    assert_eq!(lattice.active_workers(), 2);
    assert!(lattice.shards[0].is_started());
    assert!(!lattice.shards[1].is_started());
    assert!(
        fixture
            .template
            .spawned()
            .iter()
            .all(|clone| clone.config().core_id() < 2)
    );

    let fates = Fates::default();
    for (id, policy) in [RoutingPolicy::SocketLocal, RoutingPolicy::CacheLocal]
        .into_iter()
        .enumerate()
    {
        fixture.push(from_socket(id as u64, policy, 1));
    }
    fixture.push(hashed(2, u64::MAX));
    fixture.push(Tracked::new(3, &fates));
    assert_eq!(fixture.received_on(&[0, 1]), [0, 1, 2, 3]);
    assert!(fates.lock().unwrap().is_empty());

    assert!(lattice.is_drained());
    let reset = lattice.clear(Duration::from_secs(1), || {}).unwrap();
    assert_eq!(reset.active_workers, 2);
}

#[test]
fn a_socket_without_effective_cpus_neither_blocks_startup_nor_takes_frames() {
    let fixture = Fixture::new(&ALL, |config| {
        config.startup_timeout = Duration::from_secs(5);
    });
    fixture.source.set(utilization(&SOCKET_0, 4.0));

    fixture.lattice.start().unwrap();

    assert_eq!(fixture.lattice.active_workers(), 2);
    assert!(!fixture.lattice.shards[1].is_started());
    fixture.push(from_socket(1, RoutingPolicy::SocketLocal, 1));
    fixture.push(hashed(2, u64::MAX));
    assert_eq!(fixture.received_on(&[0, 1]), [1, 2]);
}

#[test]
fn a_lattice_without_any_effective_cpu_starts_and_drops_frames_plainly() {
    let fixture = Fixture::new(&ALL, |_| {});
    fixture.source.set(utilization(&[], 0.0));

    fixture.lattice.start().unwrap();

    assert_eq!(fixture.lattice.active_workers(), 0);
    assert!(!fixture.drained());
    let counts = Arc::new(LifecycleCounts::default());
    let source = Arc::new(LatticeHotSource::new());
    fixture.lattice.add_upstream(source.clone()).unwrap();
    source.accept(LifecycleFrame::new(1, &counts));
    source.accept(LifecycleFrame::killed(2, &counts));
    counts.assert_plainly_dropped(2);
}

#[test]
fn a_socket_that_loses_every_cpu_is_shut_down_and_frames_move_on() {
    let fixture = Fixture::started(&ALL);
    let retired = [fixture.clone_on(2), fixture.clone_on(3)];

    fixture.publish(&SOCKET_0);

    eventually("the retired clones to close", || {
        retired.iter().all(|clone| clone.is_closed())
    });
    assert!(!fixture.lattice.shards[1].is_started());
    assert!(fixture.lattice.lifecycle.lock().handles[1].is_none());
    assert!(!fixture.clone_on(0).is_closed());
    assert_eq!(fixture.lattice.active_workers(), 2);
    assert!(!fixture.drained());

    fixture.push(from_socket(1, RoutingPolicy::SocketLocal, 1));
    fixture.push(hashed(2, u64::MAX));
    assert_eq!(fixture.received_on(&[0, 1]), [1, 2]);

    fixture.publish(&ALL);
    eventually("the returning shard", || {
        fixture.lattice.shards[1].is_started()
    });
    assert_eq!(fixture.lattice.active_workers(), 4);
    let returned = fixture.clone_on(2);
    assert!(!Arc::ptr_eq(&returned, &retired[0]));
    fixture.push(from_socket(3, RoutingPolicy::CacheLocal, 1));
    assert_eq!(returned.receiver.received(), [3]);
}

#[test]
fn a_core_change_rebalances_only_its_shard() {
    let fixture = Fixture::started(&ALL);
    let removed = fixture.clone_on(3);

    fixture.publish(&[0, 1, 2, 3, 4, 5]);

    eventually("the removed clone to close", || removed.is_closed());
    assert_eq!(fixture.lattice.active_workers(), 3);
    assert!(fixture.lattice.shards[1].is_started());
    assert_eq!(fixture.template.spawned().len(), 4);
    assert!(!fixture.drained());
}

#[test]
fn an_update_of_the_same_topology_updates_every_shard() {
    let fixture = Fixture::started(&ALL);
    fixture.publish(&ALL);
    for core in 0..4 {
        eventually("the update", || {
            fixture.clone_on(core).updates() == [core, core]
        });
    }
    assert_eq!(fixture.template.spawned().len(), 4);
}

#[test]
fn start_needs_a_utilization_and_can_be_retried() {
    let fixture = Fixture::new(&ALL, |_| {});
    assert!(matches!(
        fixture.lattice.start(),
        Err(LatticeError::NoUtilization)
    ));
    assert_eq!(fixture.source.starts.load(Ordering::SeqCst), 0);

    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    assert_eq!(fixture.lattice.active_workers(), 4);
}

#[test]
fn start_times_out_if_a_shard_is_never_ready() {
    let fixture = Fixture::new(&ALL, |config| {
        config.startup_timeout = Duration::from_millis(20);
    });
    fixture.template.ready.store(false, Ordering::SeqCst);
    fixture.source.set(utilization(&ALL, 8.0));

    assert!(matches!(
        fixture.lattice.start(),
        Err(LatticeError::StartTimedOut)
    ));
    assert_eq!(fixture.source.starts.load(Ordering::SeqCst), 0);

    for clone in fixture.template.spawned() {
        clone.ready.store(true, Ordering::SeqCst);
    }
    fixture.lattice.start().unwrap();
    assert_eq!(fixture.source.starts.load(Ordering::SeqCst), 1);
}

#[test]
fn add_upstream_starts_the_lattice_and_feeds_it() {
    let fixture = Fixture::new(&ALL, |_| {});
    fixture.source.set(utilization(&ALL, 8.0));
    let source = Arc::new(LatticeHotSource::new());

    fixture.lattice.add_upstream(source.clone()).unwrap();

    assert_eq!(fixture.lattice.active_workers(), 4);
    source.accept(from_socket(1, RoutingPolicy::CacheLocal, 1));
    source.accept(hashed(2, 0));
    assert_eq!(fixture.received_on(&[2, 3]), [1]);
    assert_eq!(fixture.received_on(&[0, 1]), [2]);
}

#[test]
fn clear_resets_every_shard_while_ingest_is_drained() {
    let fixture = Fixture::started(&ALL);
    for core in 0..4 {
        fixture
            .clone_on(core)
            .buffered
            .store(core as u64 + 1, Ordering::SeqCst);
    }
    let drained_during = AtomicBool::new(false);

    let reset = fixture
        .lattice
        .clear(Duration::from_secs(1), || {
            drained_during.store(fixture.drained(), Ordering::SeqCst);
        })
        .unwrap();

    assert_eq!(
        reset,
        CacheReset {
            cleared_frames: 10,
            active_workers: 4
        }
    );
    assert!(drained_during.load(Ordering::SeqCst));
    assert!(!fixture.drained());
    assert!(!fixture.lattice.gate.is_resetting());
}

#[test]
fn clear_rejects_a_zero_timeout_and_a_second_reset() {
    let fixture = Fixture::started(&ALL);
    assert!(matches!(
        fixture.lattice.clear(Duration::ZERO, || {}),
        Err(LatticeError::ZeroTimeout)
    ));

    let nested = Mutex::new(None);
    fixture
        .lattice
        .clear(Duration::from_secs(1), || {
            *nested.lock().unwrap() = Some(fixture.lattice.clear(Duration::from_secs(1), || {}));
        })
        .unwrap();
    assert!(matches!(
        nested.lock().unwrap().take(),
        Some(Err(LatticeError::ResetInProgress))
    ));
}

#[test]
fn clear_before_start_clears_nothing() {
    let fixture = Fixture::new(&ALL, |_| {});
    assert_eq!(
        fixture
            .lattice
            .clear(Duration::from_secs(1), || panic!("not reached"))
            .unwrap(),
        CacheReset {
            cleared_frames: 0,
            active_workers: 0
        }
    );
}

#[test]
fn updates_during_a_clear_are_ignored() {
    let fixture = Fixture::started(&ALL);
    fixture
        .lattice
        .clear(Duration::from_secs(1), || {
            fixture
                .source
                .publish(utilization(&SOCKET_0, SOCKET_0.len() as f64));
        })
        .unwrap();
    assert_eq!(fixture.lattice.active_workers(), 4);
    assert!(!fixture.lattice.is_rebalancing());
}

#[test]
fn clear_that_outlasts_a_rebalance_leaves_ingest_drained() {
    let fixture = Fixture::started(&ALL);
    let stuck = fixture.clone_on(2);
    stuck.drained.store(false, Ordering::SeqCst);
    fixture
        .source
        .publish(utilization(&SOCKET_0, SOCKET_0.len() as f64));
    assert!(fixture.lattice.is_rebalancing());

    let error = fixture
        .lattice
        .clear(Duration::from_millis(5), || panic!("not reached"))
        .unwrap_err();
    assert!(matches!(error, LatticeError::RebalanceTimedOut(_)));
    assert_eq!(
        error.to_string(),
        "timed out waiting for lattice to finish rebalancing"
    );
    assert!(fixture.drained());

    stuck.drained.store(true, Ordering::SeqCst);
    fixture.settle();
    assert!(!fixture.drained());
}

#[test]
fn a_shard_rebalance_that_outlasts_a_clear_fails_it_and_reopens_ingest() {
    let fixture = Fixture::started(&ALL);
    let stuck = fixture.clone_on(3);
    stuck.drained.store(false, Ordering::SeqCst);
    fixture
        .source
        .publish(utilization(&[0, 1, 2, 3, 4, 5], 6.0));
    assert!(!fixture.lattice.is_rebalancing());
    assert!(fixture.lattice.shards[1].is_rebalancing());

    let error = fixture
        .lattice
        .clear(Duration::from_millis(5), || panic!("not reached"))
        .unwrap_err();
    assert!(matches!(error, LatticeError::RebalanceTimedOut(_)));
    assert!(!fixture.drained());

    stuck.drained.store(true, Ordering::SeqCst);
    fixture.settle();
}

#[test]
fn is_drained_waits_for_every_shard() {
    let fixture = Fixture::started(&ALL);
    fixture.clone_on(3).drained.store(false, Ordering::SeqCst);
    assert!(!fixture.lattice.is_drained());
    fixture.clone_on(3).drained.store(true, Ordering::SeqCst);
    assert!(fixture.lattice.is_drained());
}

#[test]
fn close_shuts_everything_down_for_good() {
    let fixture = Fixture::started(&ALL);
    fixture.lattice.close().wait();

    assert!(fixture.source.closed.load(Ordering::SeqCst));
    assert!(
        fixture
            .template
            .spawned()
            .iter()
            .all(|clone| clone.is_closed())
    );
    assert!(
        fixture
            .lattice
            .shards
            .iter()
            .all(|shard| !shard.is_started())
    );
    assert_eq!(fixture.lattice.active_workers(), 0);

    assert!(matches!(fixture.lattice.start(), Err(LatticeError::Closed)));
    let source = Arc::new(LatticeHotSource::new());
    assert!(matches!(
        fixture.lattice.add_upstream(source),
        Err(LatticeError::Closed)
    ));
    assert!(matches!(
        fixture.lattice.clear(Duration::from_secs(1), || {}),
        Err(LatticeError::Closed)
    ));
    fixture.lattice.update(&utilization(&SOCKET_0, 4.0));
    assert_eq!(fixture.template.spawned().len(), 4);
    assert!(fixture.lattice.close().is_finished());
}

#[test]
fn close_finishes_without_waiting_for_a_held_route_or_the_shutdown_timeout() {
    let fixture = Fixture::new(&ALL, |config| {
        config.shutdown_timeout = Duration::from_secs(3600);
    });
    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    for id in 0..8 {
        fixture.push(hashed(id, id));
    }
    let held = fixture.lattice.controller.hold_routing();

    let closing = fixture.lattice.close();
    eventually("the shutdown to finish with a route still held", || {
        closing.is_finished()
    });
    assert!(fixture.source.closed.load(Ordering::SeqCst));
    assert!(
        fixture
            .template
            .spawned()
            .iter()
            .all(|clone| clone.is_closed())
    );
    drop(held);
}

#[test]
fn close_gracefully_on_a_drained_lattice_finishes_without_waiting_out_its_bound() {
    let fixture = Fixture::started(&ALL);
    let closing = fixture.lattice.close_gracefully(Duration::from_secs(3600));
    eventually("the graceful shutdown to finish", || closing.is_finished());
    assert!(
        fixture
            .template
            .spawned()
            .iter()
            .all(|clone| clone.is_closed())
    );
}

#[test]
fn close_gracefully_on_a_lattice_that_never_drains_closes_it_hard() {
    let fixture = Fixture::started(&ALL);
    let stuck = fixture.clone_on(3);
    stuck.drained.store(false, Ordering::SeqCst);
    stuck.buffered.store(5, Ordering::SeqCst);

    let closing = fixture.lattice.close_gracefully(Duration::from_millis(1));
    eventually("the hard shutdown to finish", || closing.is_finished());
    assert!(stuck.is_closed());
    assert_eq!(stuck.buffered.load(Ordering::SeqCst), 0);
}

#[test]
fn close_during_a_graceful_wait_ends_it_and_shares_the_shutdown() {
    let fixture = Fixture::started(&ALL);
    fixture.clone_on(3).drained.store(false, Ordering::SeqCst);
    let graceful = fixture.lattice.close_gracefully(Duration::from_secs(3600));
    assert!(fixture.drained());
    assert!(!graceful.is_finished());

    let hard = fixture.lattice.close();
    eventually("the close to end the graceful wait", || hard.is_finished());
    assert!(graceful.is_finished());
    assert!(fixture.clone_on(3).is_closed());
}

#[test]
fn a_clear_that_ends_during_a_graceful_close_leaves_ingest_stopped() {
    let fixture = Fixture::started(&ALL);
    fixture.clone_on(3).drained.store(false, Ordering::SeqCst);
    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();
    let lattice = Arc::clone(&fixture.lattice);
    let clearing = thread::spawn(move || {
        let _ = lattice.clear(Duration::from_secs(10), || {
            entered_tx.send(()).unwrap();
            let _ = release_rx.recv_timeout(Duration::from_secs(10));
        });
    });
    entered_rx
        .recv_timeout(Duration::from_secs(10))
        .expect("the clear never reached its callback");

    let closing = fixture.lattice.close_gracefully(Duration::from_secs(3600));
    release_tx.send(()).unwrap();
    clearing.join().unwrap();
    assert!(fixture.drained());
    assert!(!closing.is_finished());
    fixture.lattice.close();
    eventually("the shutdown to finish", || closing.is_finished());
}

#[test]
fn dropping_the_lattice_during_a_graceful_close_keeps_the_graceful_wait() {
    let fixture = Fixture::started(&ALL);
    let stuck = fixture.clone_on(3);
    stuck.drained.store(false, Ordering::SeqCst);
    let graceful = fixture.lattice.close_gracefully(Duration::from_secs(3600));
    let Fixture { lattice, .. } = fixture;

    drop(lattice);
    assert!(
        !graceful.hard.load(Ordering::SeqCst),
        "the drop closed hard"
    );
    assert!(!stuck.is_closed());

    stuck.drained.store(true, Ordering::SeqCst);
    eventually("the graceful close to finish once drained", || {
        graceful.is_finished()
    });
    assert!(stuck.is_closed());
}

#[test]
fn dropping_the_lattice_closes_it_without_waiting() {
    let fixture = Fixture::new(&ALL, |config| {
        config.shutdown_timeout = Duration::from_secs(3600);
    });
    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    let held = fixture.lattice.controller.hold_routing();
    let Fixture {
        source,
        template,
        lattice,
    } = fixture;

    let (dropped_tx, dropped_rx) = mpsc::channel();
    let dropping = thread::spawn(move || {
        drop(lattice);
        dropped_tx.send(()).unwrap();
    });
    dropped_rx
        .recv_timeout(Duration::from_secs(10))
        .expect("dropping the lattice never returned");
    dropping.join().unwrap();
    eventually(
        "the dropped lattice to close with a route still held",
        || {
            source.closed.load(Ordering::SeqCst)
                && template.spawned().iter().all(|clone| clone.is_closed())
        },
    );
    drop(held);
}

#[test]
fn errors_describe_themselves() {
    assert_eq!(LatticeError::Closed.to_string(), "the lattice is closed");
    assert_eq!(
        LatticeError::NoUtilization.to_string(),
        "no utilization to start the lattice from"
    );
    assert_eq!(
        LatticeError::StartTimedOut.to_string(),
        "timed out waiting for the shards to start"
    );
    assert_eq!(
        LatticeError::Monitor(MonitorError::Closed).to_string(),
        "the utilization source failed: the monitor is closed"
    );
    assert!(
        LatticeError::Monitor(MonitorError::Closed)
            .source()
            .is_some()
    );
    assert_eq!(
        LatticeError::ResetInProgress.to_string(),
        "a lattice reset is already in progress"
    );
    assert_eq!(
        LatticeError::ZeroTimeout.to_string(),
        "a reset needs a positive timeout"
    );
    assert_eq!(
        LatticeError::SourceRefused.to_string(),
        "the upstream source attached a different upstream during registration"
    );
    assert!(LatticeError::Closed.source().is_none());
    assert!(LatticeError::SourceRefused.source().is_none());
}

#[test]
fn start_waits_for_shards_that_become_ready_late() {
    let fixture = Fixture::new(&ALL, |_| {});
    fixture.template.ready.store(false, Ordering::SeqCst);
    fixture.source.set(utilization(&ALL, 8.0));
    let template = fixture.template.clone();
    let readier = thread::spawn(move || {
        eventually("every clone", || template.spawned().len() == 4);
        thread::sleep(Duration::from_millis(20));
        for clone in template.spawned() {
            clone.ready.store(true, Ordering::SeqCst);
        }
    });

    fixture.lattice.start().unwrap();
    readier.join().unwrap();
    assert_eq!(fixture.source.starts.load(Ordering::SeqCst), 1);
}

#[test]
fn a_topology_change_during_a_rebalance_waits_for_the_next_update() {
    let fixture = Fixture::started(&ALL);
    let stuck = fixture.clone_on(2);
    stuck.drained.store(false, Ordering::SeqCst);
    fixture
        .source
        .publish(utilization(&SOCKET_0, SOCKET_0.len() as f64));
    assert!(fixture.lattice.is_rebalancing());

    fixture.source.publish(utilization(&[0, 1], 2.0));
    assert_eq!(fixture.lattice.shards[0].active_cores(), 2);

    stuck.drained.store(true, Ordering::SeqCst);
    fixture.settle();
    assert_eq!(fixture.lattice.shards[0].active_cores(), 2);
    fixture.publish(&[0, 1]);
    assert_eq!(fixture.lattice.shards[0].active_cores(), 1);
}

#[test]
fn clear_waits_out_a_rebalance() {
    let fixture = Fixture::started(&ALL);
    let stuck = fixture.clone_on(2);
    stuck.drained.store(false, Ordering::SeqCst);
    fixture
        .source
        .publish(utilization(&SOCKET_0, SOCKET_0.len() as f64));
    let releaser = thread::spawn(move || {
        thread::sleep(Duration::from_millis(20));
        stuck.drained.store(true, Ordering::SeqCst);
    });

    let reset = fixture
        .lattice
        .clear(Duration::from_secs(10), || {})
        .unwrap();
    releaser.join().unwrap();
    assert_eq!(reset.active_workers, 2);
}

// ---------------------------------------------------------------------------------------------
// The placement policy.

fn cpus(list: &[usize]) -> CpuSet {
    list.iter().copied().collect()
}

#[test]
fn the_placement_policy_can_only_be_set_before_the_lattice_starts() {
    let fixture = Fixture::new(&ALL, |_| {});
    // Not started: allowed, and a second call replaces the first.
    fixture
        .lattice
        .set_placement_policy(|_, _| false)
        .expect("not started");
    fixture
        .lattice
        .set_placement_policy(|_, _| false)
        .expect("still not started");
    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    assert!(matches!(
        fixture.lattice.set_placement_policy(|_, _| false),
        Err(LatticeError::Running)
    ));
    // A closed lattice may still have frames winding down: refused too.
    fixture.lattice.close().wait();
    assert!(matches!(
        fixture.lattice.set_placement_policy(|_, _| false),
        Err(LatticeError::Closed)
    ));
}

#[test]
fn the_placement_policy_runs_first_and_sees_the_cpus_the_lattice_routes_with() {
    let fixture = Fixture::new(&ALL, |_| {});
    let seen = Arc::new(Mutex::new(Vec::new()));
    let sink = seen.clone();
    fixture
        .lattice
        .set_placement_policy(move |frame, cpus| {
            // Nothing has routed the frame yet: it still has the origin it was made with.
            sink.lock()
                .unwrap()
                .push((frame.header().origin().is_none(), cpus.clone()));
            frame.header_mut().set_origin(Some(CpuInfo {
                cpu: 6,
                core: 3,
                socket: 1,
            }));
            frame
                .header_mut()
                .set_routing_policy(RoutingPolicy::CacheLocal);
            true
        })
        .unwrap();
    fixture
        .source
        .set(utilization(&[0, 1, 2, 3, 4, 5, 6, 7], 8.0));
    fixture.lattice.start().unwrap();
    fixture.push(frame(1));
    // The policy chose core 3 of socket 1, and the routing that follows honoured it.
    assert_eq!(fixture.clone_on(3).receiver.received(), [1]);
    assert_eq!(
        *seen.lock().unwrap(),
        [(true, cpus(&ALL))],
        "the policy saw the unrouted frame and the lattice's effective CPUs"
    );
}

fn picker_policy(
    long: impl Fn(&FrameBox) -> bool + Send + Sync + 'static,
    a: &[usize],
    b: &[usize],
) -> impl Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static {
    PlacementPicker::new(two_sockets(), long, cpus(a), cpus(b)).into_policy()
}

#[test]
fn frames_land_on_the_core_the_picker_chose() {
    let fixture = Fixture::new(&ALL, |_| {});
    // Even ids go to core 2 (CPU 4), odd ones to core 1 (CPU 2).
    fixture
        .lattice
        .set_placement_policy(picker_policy(
            |frame| frame.header().id_hash().is_multiple_of(2),
            &[4],
            &[2],
        ))
        .unwrap();
    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    for id in 0..200u64 {
        fixture.push(hashed(id, id.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
    }
    let on_core_2 = fixture.clone_on(2).receiver.received();
    let on_core_1 = fixture.clone_on(1).receiver.received();
    assert_eq!(on_core_2.len(), 100);
    assert!(on_core_2.iter().all(|id| id % 2 == 0));
    assert_eq!(on_core_1.len(), 100);
    assert!(on_core_1.iter().all(|id| id % 2 == 1));
    assert!(fixture.clone_on(0).receiver.received().is_empty());
    assert!(fixture.clone_on(3).receiver.received().is_empty());
}

#[test]
fn with_every_core_active_ordered_lanes_never_land_on_the_long_call_cores() {
    let fixture = Fixture::new(&ALL, |_| {});
    // Long calls (every third id) go to the cores of set A (2 and 3); everything else, the ordered lanes, to B (0, 1).
    fixture
        .lattice
        .set_placement_policy(picker_policy(
            |frame| frame.header().id_hash().is_multiple_of(3),
            &[4, 5, 6, 7],
            &[0, 1, 2, 3],
        ))
        .unwrap();
    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    for id in 0..600u64 {
        fixture.push(hashed(id, id.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
    }
    let in_a = fixture.received_on(&[2, 3]);
    let in_b = fixture.received_on(&[0, 1]);
    assert_eq!(in_a.len() + in_b.len(), 600);
    assert!(
        in_a.iter().all(|id| id % 3 == 0),
        "an ordered lane reached A"
    );
    assert!(in_b.iter().all(|id| id % 3 != 0), "a long call reached B");
    assert_eq!(in_a.len(), 200);
    // Both cores of each set are used: the hash spreads within the chosen set.
    assert!(!fixture.clone_on(2).receiver.received().is_empty());
    assert!(!fixture.clone_on(3).receiver.received().is_empty());
    assert!(!fixture.clone_on(0).receiver.received().is_empty());
    assert!(!fixture.clone_on(1).receiver.received().is_empty());
}

#[test]
#[allow(clippy::disallowed_methods)] // The test's own threads stand for producers.
fn the_policy_and_the_predicate_run_from_many_threads_at_once() {
    const THREADS: usize = 8;
    const PER_THREAD: u64 = if cfg!(miri) { 20 } else { 2_000 };
    let fixture = Fixture::new(&ALL, |_| {});
    let calls = Arc::new(AtomicUsize::new(0));
    let inside = Arc::new(AtomicUsize::new(0));
    let overlapped = Arc::new(AtomicBool::new(false));
    let (counted, busy, overlap) = (calls.clone(), inside.clone(), overlapped.clone());
    let picker = PlacementPicker::new(
        two_sockets(),
        move |frame: &FrameBox| {
            // Concurrency is the point: the predicate is re-entrant, and sees its peers.
            if busy.fetch_add(1, Ordering::AcqRel) > 0 {
                overlap.store(true, Ordering::Release);
            }
            std::hint::spin_loop();
            busy.fetch_sub(1, Ordering::AcqRel);
            frame.header().id_hash().is_multiple_of(2)
        },
        cpus(&[4, 5, 6, 7]),
        cpus(&[0, 1, 2, 3]),
    );
    fixture
        .lattice
        .set_placement_policy(move |frame, set| {
            counted.fetch_add(1, Ordering::Relaxed);
            picker.pick(frame, set)
        })
        .unwrap();
    fixture.source.set(utilization(&ALL, 8.0));
    fixture.lattice.start().unwrap();
    thread::scope(|scope| {
        for thread in 0..THREADS as u64 {
            let fixture = &fixture;
            scope.spawn(move || {
                for i in 0..PER_THREAD {
                    let id = thread * PER_THREAD + i;
                    fixture.push(hashed(id, id.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
                }
            });
        }
    });
    let total = THREADS as u64 * PER_THREAD;
    assert_eq!(
        calls.load(Ordering::Relaxed) as u64,
        total,
        "once per frame"
    );
    let in_a = fixture.received_on(&[2, 3]);
    let in_b = fixture.received_on(&[0, 1]);
    assert_eq!(in_a.len() as u64 + in_b.len() as u64, total);
    assert!(in_a.iter().all(|id| id % 2 == 0));
    assert!(in_b.iter().all(|id| id % 2 == 1));
    if !cfg!(miri) {
        assert!(
            overlapped.load(Ordering::Acquire),
            "the producers did run the predicate at the same time"
        );
    }
}

#[allow(clippy::disallowed_methods, reason = "test hang guard")]
fn wait_until_deterministic(what: &str, mut condition: impl FnMut() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !condition() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::yield_now();
    }
}

#[test]
fn ticks_take_no_lifecycle_lock_inside_a_hot_scope() {
    let fixture = Fixture::started(&ALL);
    let sample = utilization(&ALL, 8.0);
    for tick in 1..=8 {
        {
            let _hot = HotScope::enter();
            fixture.lattice.update(&sample);
        }
        let expected = 1 + tick;
        // Wait until every clone has received this tick and both shard tasks have exited the
        // update gate (releasing each shard's tick_view) before issuing the next tick, since
        // concurrent steady-state updates for the same shard are skipped by design.
        wait_until_deterministic("steady-state tick updates", || {
            (0..4).all(|core| fixture.clone_on(core).updates().len() == expected)
                && fixture.lattice.gate.state.load(Ordering::Acquire) & GATE_IN_FLIGHT_MASK == 0
        });
    }
    assert_eq!(fixture.template.spawned().len(), 4);
}

#[test]
fn contended_lattice_update_returns_without_blocking() {
    let fixture = Fixture::started(&ALL);
    let held = fixture
        .lattice
        .update_state
        .try_claim()
        .expect("update_state is free after start");

    let lattice = Arc::clone(&fixture.lattice);
    let submitter = thread::spawn(move || {
        let _hot = HotScope::enter();
        lattice.update(&utilization(&ALL, 6.0));
    });
    // Submitter returns immediately without waiting for `held`.
    submitter.join().unwrap();

    drop(held);
    // The contended sample was skipped rather than queued, and later updates deliver normally.
    for core in 0..4 {
        assert_eq!(
            *fixture.clone_on(core).quotas.lock().unwrap(),
            [2.0],
            "contended update must not have been queued or applied"
        );
    }
    {
        let _hot = HotScope::enter();
        fixture.lattice.update(&utilization(&ALL, 4.0));
    }
    for core in 0..4 {
        wait_until_deterministic("post-contention quota delivery", || {
            fixture.clone_on(core).quotas.lock().unwrap().len() == 2
        });
        assert_eq!(
            *fixture.clone_on(core).quotas.lock().unwrap(),
            [2.0, 1.0],
            "only the initial quota and the uncontended follow-up quota are delivered"
        );
    }
}

#[test]
fn concurrent_updates_and_close_drain_cleanly_without_deadlock() {
    let fixture = Fixture::started(&ALL);
    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();
    let (close_done_tx, close_done_rx) = mpsc::channel();

    let lattice_for_holder = Arc::clone(&fixture.lattice);
    let holder = thread::spawn(move || {
        let _guard = lattice_for_holder
            .gate
            .try_enter()
            .expect("gate is open before close");
        entered_tx.send(()).unwrap();
        release_rx.recv_timeout(Duration::from_secs(10)).unwrap();
    });
    entered_rx.recv_timeout(Duration::from_secs(10)).unwrap();

    let lattice_for_close = Arc::clone(&fixture.lattice);
    let closer = thread::spawn(move || {
        lattice_for_close.close().wait();
        close_done_tx.send(()).unwrap();
    });

    wait_until_deterministic("close to mark the gate closed", || {
        fixture.lattice.gate.is_closed()
    });
    // While the in-flight update gate is held, new updates return immediately without entering,
    // and `close` has not finished yet.
    assert!(close_done_rx.try_recv().is_err());
    {
        let _hot = HotScope::enter();
        fixture.lattice.update(&utilization(&ALL, 8.0));
    }
    release_tx.send(()).unwrap();
    holder.join().unwrap();
    close_done_rx.recv_timeout(Duration::from_secs(10)).unwrap();
    closer.join().unwrap();
    assert_eq!(fixture.lattice.active_workers(), 0);
}

#[test]
fn concurrent_updates_and_clear_wait_for_in_flight_update_and_resume() {
    let fixture = Fixture::started(&ALL);
    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();
    let cleared_entered = Arc::new(AtomicBool::new(false));

    let lattice_for_holder = Arc::clone(&fixture.lattice);
    let holder = thread::spawn(move || {
        let _guard = lattice_for_holder
            .gate
            .try_enter()
            .expect("gate is open before clear");
        entered_tx.send(()).unwrap();
        release_rx.recv_timeout(Duration::from_secs(10)).unwrap();
    });
    entered_rx.recv_timeout(Duration::from_secs(10)).unwrap();

    let lattice_for_clear = Arc::clone(&fixture.lattice);
    let cleared_flag = Arc::clone(&cleared_entered);
    let clearer = thread::spawn(move || {
        lattice_for_clear
            .clear(Duration::from_secs(10), || {
                cleared_flag.store(true, Ordering::SeqCst);
            })
            .unwrap()
    });

    wait_until_deterministic("clear to set resetting bit", || {
        fixture.lattice.gate.is_resetting()
    });
    assert!(
        !cleared_entered.load(Ordering::SeqCst),
        "clear must wait for the in-flight update to exit before running reset_while_drained"
    );
    release_tx.send(()).unwrap();
    holder.join().unwrap();
    let reset = clearer.join().unwrap();
    assert_eq!(reset.active_workers, 4);
    assert!(cleared_entered.load(Ordering::SeqCst));

    // Steady-state updates work normally again after clear completes.
    {
        let _hot = HotScope::enter();
        fixture.lattice.update(&utilization(&ALL, 8.0));
    }
    for core in 0..4 {
        wait_until_deterministic("post-clear steady-state tick", || {
            fixture.clone_on(core).updates().len() == 2
        });
    }
}

#[cfg(debug_assertions)]
#[test]
fn dropping_the_last_handle_of_a_closed_lattice_in_a_hot_scope_takes_no_lock() {
    let mapper = Arc::new(TopologyMapper::with_topology(
        two_sockets(),
        &ALL.iter().copied().collect(),
    ));
    let monitor = Arc::new(ResourceMonitor::new(mapper.clone()).unwrap());
    let mut config = LatticeConfig::new(TestClone::template());
    config.shutdown_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::with_source(config, mapper, monitor.clone());
    let closing = lattice.close();
    eventually("the shutdown to finish", || closing.is_finished());
    // The shutdown thread lets go of its handle after it finishes; the lattice's is the last one.
    eventually("the lattice to hold the last monitor handle", || {
        Arc::strong_count(&monitor) == 2
    });
    drop(monitor);

    let taken = HotScope::count_lifecycle_locks(|| drop(lattice));
    assert_eq!(taken, 0, "the last drop took a lifecycle lock");
}

#[test]
fn add_upstream_refuses_wrapper_that_attaches_inner_source() {
    let fixture = Fixture::started(&ALL);
    let inner = Arc::new(LatticeHotSource::new());
    let wrapper = DelegatingWrapper::new(inner.clone(), true);

    assert!(matches!(
        fixture.lattice.add_upstream(wrapper.clone()),
        Err(LatticeError::SourceRefused)
    ));
    assert!(wrapper.is_complete());
    assert!(inner.is_complete());
    assert_eq!(fixture.lattice.registry().upstream_handle_count(), 0);

    // Standard self-attaching source still succeeds.
    let good = Arc::new(LatticeHotSource::new());
    fixture.lattice.add_upstream(good).unwrap();
    assert_eq!(fixture.lattice.registry().upstream_handle_count(), 1);
}

fn close_within_hang_guard(lattice: &Arc<ControlPlaneLattice>, guard: Duration, what: &str) {
    let closing = lattice.close();
    let (done_tx, done_rx) = mpsc::channel();
    thread::scope(|scope| {
        scope.spawn(move || {
            closing.wait();
            let _ = done_tx.send(());
        });
        done_rx
            .recv_timeout(guard)
            .unwrap_or_else(|_| panic!("timed out waiting for {what}"));
    });
}

fn two_allowed_cpus() -> Option<Vec<usize>> {
    use crate::control_plane::testing::SMT_CORE;
    use euhedral_hardware_utils::affinity::base_mask;
    use euhedral_hardware_utils::topology::Topology;

    if let Some((_, cpus)) = SMT_CORE.as_ref()
        && cpus.len() >= 2
    {
        return Some(cpus[..2].to_vec());
    }
    let allowed = base_mask();
    let cpus: Vec<usize> = Topology::system()
        .core_infos()
        .iter()
        .rev()
        .flat_map(|core| core.cpus.iter())
        .filter(|&cpu| allowed.contains(cpu))
        .take(2)
        .collect();
    (cpus.len() >= 2).then_some(cpus)
}

#[test]
fn external_wake_keeps_primary_active_and_wakes_workers_from_hot_scope() {
    use crate::config::{DeepIdlePolicy, FragmentConfig, IdlePolicy};
    use crate::control_plane::testing::pinned_turn;
    use crate::frames::{Frame, FrameError, FrameHeader, RunnableFrame};
    use crate::impls::{BaseCloneableObject, DefaultExecutor};
    use crate::ingest::{IngestSink, QueueIngestSink};
    use euhedral_hardware_utils::topology::Topology;
    use std::collections::BTreeSet;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some(cpus) = two_allowed_cpus() else {
        return;
    };
    let _turn = pinned_turn();

    let fragment = FragmentConfig::default().with_idle_policy(
        IdlePolicy::default().with_deep_idle(DeepIdlePolicy::ExternalWake {
            after: Duration::ZERO,
        }),
    );
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "deep-idle-external".into();
    config.allowed_cpus = cpus.iter().copied().collect();
    config.startup_timeout = HANG_GUARD;
    config.shutdown_timeout = HANG_GUARD;

    let lattice = ControlPlaneLattice::new(config).unwrap();
    struct CloseGuard(Option<Arc<ControlPlaneLattice>>);
    impl Drop for CloseGuard {
        fn drop(&mut self) {
            if let Some(lattice) = self.0.take() {
                lattice.close().wait();
            }
        }
    }
    let mut guard = CloseGuard(Some(Arc::clone(&lattice)));

    let sink = QueueIngestSink::new();
    lattice.add_upstream(sink.delegate()).unwrap();
    let hot = Arc::new(LatticeHotSource::new());
    lattice.add_upstream(hot.clone()).unwrap();

    if lattice.registry().thread_count() < 2 {
        let lattice = guard.0.take().unwrap();
        close_within_hang_guard(&lattice, HANG_GUARD, "external-wake lattice close");
        return;
    }

    // Push a CacheLocal frame targeting the non-primary CPU directly into its cache. If that
    // worker is already parked under ExternalWake, it will run once the primary worker calls
    // `lattice.wake()` below.
    let non_primary_cpu = cpus
        .iter()
        .copied()
        .find(|&cpu| lattice.registry().thread_rank(cpu).is_some_and(|r| r > 1));
    let (targeted_tx, targeted_rx) = mpsc::channel();
    if let Some(target_cpu) = non_primary_cpu
        && let Some(origin) = Topology::system().cpu_info(target_cpu).copied()
    {
        let mut frame = RunnableFrame::new(
            1000,
            Arc::new(move || {
                let _ = targeted_tx.send(target_cpu);
            }),
        );
        frame.header_mut().set_origin(Some(origin));
        frame
            .header_mut()
            .set_routing_policy(RoutingPolicy::CacheLocal);
        hot.accept(frame.into_box());
    } else {
        drop(targeted_tx);
    }

    // Submit an unordered frame: the primary worker stays active under ExternalWake and executes
    // it, calling `lattice.wake()` inside the worker's HotScope without taking lifecycle locks.
    struct WakeFromHotScope {
        lattice: Arc<ControlPlaneLattice>,
        tx: mpsc::Sender<(u64, u64)>,
    }
    impl Frame for WakeFromHotScope {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            let before = self.lattice.registry().wake_epoch();
            #[cfg(debug_assertions)]
            {
                let locks = HotScope::count_lifecycle_locks(|| self.lattice.wake());
                assert_eq!(
                    locks, 0,
                    "lattice.wake() must take zero lifecycle locks in HotScope"
                );
            }
            #[cfg(not(debug_assertions))]
            self.lattice.wake();
            let after = self.lattice.registry().wake_epoch();
            let _ = self.tx.send((before, after));
            Ok(())
        }
    }

    let (wake_tx, wake_rx) = mpsc::channel();
    let mut header = FrameHeader::new(1);
    header.randomize_hash(7);
    assert!(
        sink.offer(FrameBox::new(
            header,
            WakeFromHotScope {
                lattice: Arc::clone(&lattice),
                tx: wake_tx,
            },
        ))
        .is_ok()
    );
    let (before_epoch, after_epoch) = wake_rx
        .recv_timeout(HANG_GUARD)
        .expect("primary worker did not execute trigger frame under ExternalWake");
    assert!(
        after_epoch > before_epoch,
        "lattice.wake() from primary worker did not advance wake_epoch"
    );

    if let Some(target_cpu) = non_primary_cpu {
        let ran = targeted_rx
            .recv_timeout(HANG_GUARD)
            .expect("non-primary worker did not wake and execute its cached frame");
        assert_eq!(ran, target_cpu);
    }

    // Subsequent batch of unordered frames completes cleanly after wake.
    const BATCH: u64 = 32;
    let (batch_tx, batch_rx) = mpsc::channel();
    for id in 0..BATCH {
        let tx = batch_tx.clone();
        let mut frame = RunnableFrame::new(
            id,
            Arc::new(move || {
                let _ = tx.send(id);
            }),
        );
        frame.header_mut().randomize_hash(id + 101);
        assert!(sink.offer(frame.into_box()).is_ok());
    }
    let deadline = Instant::now() + HANG_GUARD;
    let mut completed = BTreeSet::new();
    for _ in 0..BATCH {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let id = batch_rx
            .recv_timeout(remaining)
            .expect("post-wake batch frame did not complete");
        assert!(completed.insert(id), "duplicate execution of frame {id}");
    }
    assert_eq!(completed.len(), BATCH as usize);

    sink.complete_gracefully();
    let lattice = guard.0.take().unwrap();
    close_within_hang_guard(&lattice, HANG_GUARD, "external-wake lattice close");
}

#[test]
fn timed_deep_idle_wakes_and_closes_without_waiting_out_long_park() {
    use crate::config::{DeepIdlePolicy, FragmentConfig, IdlePolicy};
    use crate::control_plane::testing::{SINGLE_CORE, pinned_turn};
    use crate::frames::RunnableFrame;
    use crate::impls::{BaseCloneableObject, DefaultExecutor};
    use crate::ingest::{IngestSink, QueueIngestSink};
    use std::collections::BTreeSet;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some((_, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _turn = pinned_turn();

    let fragment = FragmentConfig::default().with_idle_policy(
        IdlePolicy::default().with_deep_idle(DeepIdlePolicy::Timed {
            after: Duration::ZERO,
            park: Duration::from_secs(60),
        }),
    );
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "deep-idle-timed".into();
    config.allowed_cpus = [cpu].into_iter().collect();
    config.startup_timeout = HANG_GUARD;
    config.shutdown_timeout = HANG_GUARD;

    let lattice = ControlPlaneLattice::new(config).unwrap();
    struct CloseGuard(Option<Arc<ControlPlaneLattice>>);
    impl Drop for CloseGuard {
        fn drop(&mut self) {
            if let Some(lattice) = self.0.take() {
                lattice.close().wait();
            }
        }
    }
    let mut guard = CloseGuard(Some(Arc::clone(&lattice)));

    lattice.start().unwrap();
    if lattice.active_workers() == 0 {
        let lattice = guard.0.take().unwrap();
        close_within_hang_guard(&lattice, HANG_GUARD, "timed deep-idle lattice close");
        return;
    }

    let sink = QueueIngestSink::new();
    lattice.add_upstream(sink.delegate()).unwrap();

    // Offer both an unordered and an ordered frame, then wake the worker so it exits the 60s park
    // immediately and processes both without re-parking while its cache holds the staged frame.
    let (done_tx, done_rx) = mpsc::channel();
    {
        let tx = done_tx.clone();
        let mut unordered = RunnableFrame::new(
            1,
            Arc::new(move || {
                let _ = tx.send(1u64);
            }),
        );
        unordered.header_mut().randomize_hash(11);
        assert!(sink.offer(unordered.into_box()).is_ok());

        let tx = done_tx.clone();
        let ordered = RunnableFrame::new(
            2,
            Arc::new(move || {
                let _ = tx.send(2u64);
            }),
        );
        assert!(sink.offer(ordered.into_box()).is_ok());
    }
    lattice.wake();

    let deadline = Instant::now() + HANG_GUARD;
    let mut seen = BTreeSet::new();
    for _ in 0..2 {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let id = done_rx
            .recv_timeout(remaining)
            .expect("worker did not wake from 60s Timed deep-idle park to run frame");
        seen.insert(id);
    }
    assert_eq!(seen, BTreeSet::from([1, 2]));

    sink.complete_gracefully();
    let lattice = guard.0.take().unwrap();
    close_within_hang_guard(&lattice, HANG_GUARD, "timed deep-idle lattice close");
}

fn await_close_handle_within_hang_guard(handle: &CloseHandle, guard: Duration, what: &str) {
    let deadline = Instant::now() + guard;
    while !handle.is_finished() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::yield_now();
    }
}

#[test]
fn close_gracefully_waits_for_directly_pulled_frame_in_progress() {
    use crate::config::FragmentConfig;
    use crate::control_plane::testing::{SINGLE_CORE, pinned_turn};
    use crate::frames::{Frame, FrameError, FrameHeader};
    use crate::impls::{BaseCloneableObject, DefaultExecutor};
    use crate::ingest::{IngestSink, QueueIngestSink};

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some((_, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _turn = pinned_turn();

    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        FragmentConfig::default(),
        DefaultExecutor::new(),
    )));
    config.name = "graceful-direct-pull".into();
    config.allowed_cpus = [cpu].into_iter().collect();
    config.startup_timeout = HANG_GUARD;
    config.shutdown_timeout = HANG_GUARD;

    let lattice = ControlPlaneLattice::new(config).unwrap();
    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();
    let (done_tx, done_rx) = mpsc::channel();
    let completed = Arc::new(AtomicBool::new(false));

    struct Cleanup {
        lattice: Option<Arc<ControlPlaneLattice>>,
        release: mpsc::Sender<()>,
    }
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = self.release.send(());
            if let Some(lattice) = self.lattice.take() {
                lattice.close().wait();
            }
        }
    }
    let mut cleanup = Cleanup {
        lattice: Some(Arc::clone(&lattice)),
        release: release_tx.clone(),
    };

    lattice.start().unwrap();
    if lattice.active_workers() == 0 {
        let lattice = cleanup.lattice.take().unwrap();
        close_within_hang_guard(&lattice, HANG_GUARD, "direct-pull lattice close");
        return;
    }

    struct GatedPullFrame {
        entered: mpsc::Sender<()>,
        release: mpsc::Receiver<()>,
        completed: Arc<AtomicBool>,
        done: mpsc::Sender<()>,
    }
    impl Frame for GatedPullFrame {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            let _ = self.entered.send(());
            let _ = self.release.recv_timeout(HANG_GUARD);
            self.completed.store(true, Ordering::Release);
            let _ = self.done.send(());
            Ok(())
        }
    }

    let sink = QueueIngestSink::new();
    let mut header = FrameHeader::new(11);
    header.randomize_hash(77);
    assert!(
        sink.offer(FrameBox::new(
            header,
            GatedPullFrame {
                entered: entered_tx,
                release: release_rx,
                completed: Arc::clone(&completed),
                done: done_tx,
            },
        ))
        .is_ok()
    );
    lattice.add_upstream(sink.delegate()).unwrap();

    entered_rx
        .recv_timeout(HANG_GUARD)
        .expect("worker did not pull and enter unordered frame");
    assert!(
        !lattice.is_drained(),
        "lattice must report undrained while a directly pulled frame executes"
    );

    let closing = lattice.close_gracefully(HANG_GUARD);
    assert!(
        !closing.is_finished(),
        "close_gracefully finished before the in-progress pulled frame completed"
    );
    assert!(!completed.load(Ordering::Acquire));

    release_tx.send(()).unwrap();
    done_rx
        .recv_timeout(HANG_GUARD)
        .expect("directly pulled frame did not finish after release");
    await_close_handle_within_hang_guard(
        &closing,
        HANG_GUARD,
        "graceful close after directly pulled frame",
    );
    cleanup.lattice.take();
    assert!(completed.load(Ordering::Acquire));
    assert!(closing.is_finished());
    assert!(lattice.is_drained());
    sink.complete_gracefully();
}

#[test]
fn close_gracefully_waits_for_cached_ordered_frames_before_closing() {
    use crate::config::FragmentConfig;
    use crate::control_plane::testing::{SINGLE_CORE, pinned_turn};
    use crate::frames::{Frame, FrameError, FrameHeader, TypedFrame};
    use crate::impls::{BaseCloneableObject, DefaultExecutor};
    use crate::ingest::{IngestSink, QueueIngestSink};
    use std::num::NonZeroU64;
    use std::panic::panic_any;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    let Some((_, cpu)) = *SINGLE_CORE else {
        return;
    };
    let _turn = pinned_turn();

    // Poll mode runs at most POLL_MODE_MAX_BATCH (2) cached frames per cycle, so staging 3 ordered
    // frames in one request_on batch leaves the 3rd frame cached across an in_progress == 0 cycle
    // boundary while close_gracefully is waiting.
    let fragment = FragmentConfig::default()
        .with_max_batch_size(NonZeroU64::new(FragmentConfig::POLL_MODE_MAX_BATCH).unwrap());
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "graceful-ordered-cache".into();
    config.allowed_cpus = [cpu].into_iter().collect();
    config.startup_timeout = HANG_GUARD;
    config.shutdown_timeout = HANG_GUARD;

    let lattice = ControlPlaneLattice::new(config).unwrap();
    let (first_entered_tx, first_entered_rx) = mpsc::channel();
    let (first_release_tx, first_release_rx) = mpsc::channel::<()>();
    let (third_entered_tx, third_entered_rx) = mpsc::channel();
    let (third_release_tx, third_release_rx) = mpsc::channel::<()>();
    let (third_done_tx, third_done_rx) = mpsc::channel();
    let order = Arc::new(Mutex::new(Vec::new()));

    struct Cleanup {
        lattice: Option<Arc<ControlPlaneLattice>>,
        releases: Vec<mpsc::Sender<()>>,
    }
    impl Drop for Cleanup {
        fn drop(&mut self) {
            for tx in &self.releases {
                let _ = tx.send(());
            }
            if let Some(lattice) = self.lattice.take() {
                lattice.close().wait();
            }
        }
    }
    let mut cleanup = Cleanup {
        lattice: Some(Arc::clone(&lattice)),
        releases: vec![first_release_tx.clone(), third_release_tx.clone()],
    };

    lattice.start().unwrap();
    if lattice.active_workers() == 0 {
        let lattice = cleanup.lattice.take().unwrap();
        close_within_hang_guard(&lattice, HANG_GUARD, "ordered-cache lattice close");
        return;
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Execute(u64),
        FinalizerEntered,
        PayloadDropped,
    }

    struct PanickingPayload(Arc<Mutex<Vec<Event>>>);

    impl Drop for PanickingPayload {
        fn drop(&mut self) {
            self.0.lock().unwrap().push(Event::PayloadDropped);
            panic!("ordered finalizer payload panicked during drop");
        }
    }

    struct OrderedStepFrame {
        step: u64,
        order: Arc<Mutex<Vec<Event>>>,
        entered: Option<mpsc::Sender<()>>,
        release: Option<mpsc::Receiver<()>>,
        done: Option<mpsc::Sender<()>>,
    }
    impl Frame for OrderedStepFrame {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.order.lock().unwrap().push(Event::Execute(self.step));
            if let Some(entered) = &self.entered {
                let _ = entered.send(());
            }
            if let Some(release) = &self.release {
                let _ = release.recv_timeout(HANG_GUARD);
            }
            if let Some(done) = &self.done {
                let _ = done.send(());
            }
            Ok(())
        }

        fn do_finally(frame: TypedFrame<Self>) {
            if frame.step == 2 {
                frame.order.lock().unwrap().push(Event::FinalizerEntered);
                panic_any(PanickingPayload(Arc::clone(&frame.order)));
            }
        }
    }

    // Offer all 3 ordered frames (same id_hash, no randomize_hash) before attaching the sink so
    // the worker's first request_on batch stages all 3 into the cache via push_direct.
    let sink = QueueIngestSink::new();
    let stream_id = 505;
    assert!(
        sink.offer(FrameBox::new(
            FrameHeader::new(stream_id),
            OrderedStepFrame {
                step: 1,
                order: Arc::clone(&order),
                entered: Some(first_entered_tx),
                release: Some(first_release_rx),
                done: None,
            },
        ))
        .is_ok()
    );
    assert!(
        sink.offer(FrameBox::new(
            FrameHeader::new(stream_id),
            OrderedStepFrame {
                step: 2,
                order: Arc::clone(&order),
                entered: None,
                release: None,
                done: None,
            },
        ))
        .is_ok()
    );
    assert!(
        sink.offer(FrameBox::new(
            FrameHeader::new(stream_id),
            OrderedStepFrame {
                step: 3,
                order: Arc::clone(&order),
                entered: Some(third_entered_tx),
                release: Some(third_release_rx),
                done: Some(third_done_tx),
            },
        ))
        .is_ok()
    );
    lattice.add_upstream(sink.delegate()).unwrap();

    first_entered_rx
        .recv_timeout(HANG_GUARD)
        .expect("worker did not stage and start first ordered frame");
    assert!(!lattice.is_drained());

    let closing = lattice.close_gracefully(HANG_GUARD);
    assert!(
        !closing.is_finished(),
        "close_gracefully finished while ordered frames were still cached and running"
    );

    // Release frame 1. Frame 2 panics in its finalizer, and frame 3 must still enter and finish
    // before close_gracefully completes.
    first_release_tx.send(()).unwrap();
    third_entered_rx
        .recv_timeout(HANG_GUARD)
        .expect("close_gracefully closed early before cached third ordered frame ran");
    assert!(
        !lattice.is_drained(),
        "lattice must report undrained while the third cached ordered frame executes"
    );
    assert!(
        !closing.is_finished(),
        "close_gracefully finished before the third ordered frame completed"
    );

    third_release_tx.send(()).unwrap();
    third_done_rx
        .recv_timeout(HANG_GUARD)
        .expect("third ordered frame did not finish after release");
    await_close_handle_within_hang_guard(
        &closing,
        HANG_GUARD,
        "graceful close after cached ordered frames",
    );
    cleanup.lattice.take();
    assert_eq!(
        *order.lock().unwrap(),
        [
            Event::Execute(1),
            Event::Execute(2),
            Event::FinalizerEntered,
            Event::PayloadDropped,
            Event::Execute(3),
        ],
    );
    assert!(closing.is_finished());
    assert!(lattice.is_drained());
    sink.complete_gracefully();
}
