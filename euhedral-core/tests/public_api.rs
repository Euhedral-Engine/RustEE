#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "public-API tests use channels and hang guards for deterministic thread checks"
)]

use euhedral_core::config::cache_config::CacheConfig;
use euhedral_core::config::clone_config::CloneConfig;
use euhedral_core::config::fragment_config::FragmentConfig;
use euhedral_core::config::idle_policy::{DeepIdlePolicy, IdlePolicy};
use euhedral_core::config::idle_timing::FixedTiming;
use euhedral_core::config::lattice_config::LatticeConfig;
use euhedral_core::config::liveness::CloneLivenessRegistry;
use euhedral_core::control_plane::cache::{CacheDirectory, ControlPlaneCache, locality_allows};
use euhedral_core::control_plane::countdown::Countdown;
use euhedral_core::control_plane::decision_tree::{
    BodyCost, BodyCostView, DIRECT_EXECUTION_BODY_WEIGHT, DecisionTree, EXPENSIVE_BODY_WEIGHT,
    ExecutionPath,
};
use euhedral_core::control_plane::fragment::ControlPlaneFragment;
use euhedral_core::control_plane::lattice::ControlPlaneLattice;
use euhedral_core::control_plane::participation;
use euhedral_core::control_plane::placement::PlacementPicker;
use euhedral_core::control_plane::shard::ControlPlaneShard;
use euhedral_core::flow_control::RoutingPolicy;
use euhedral_core::flow_control::edge::{LatticeEdge, LatticeNode};
use euhedral_core::flow_control::hot_receiver::LatticeHotReceiver;
use euhedral_core::flow_control::hot_source::LatticeHotSource;
use euhedral_core::flow_control::placement::Placement;
use euhedral_core::flow_control::registry::{ThreadQueueHandle, UpstreamRegistry};
use euhedral_core::flow_control::upstream_queue::{ClaimKey, PullBucketDivisionMode};
use euhedral_core::flow_control::vertex::{LatticeVertex, Router};
use euhedral_core::flow_control::views::ViewHandle;
use euhedral_core::frames::array::ArrayFrame;
use euhedral_core::frames::benchmark::BenchmarkFrame;
use euhedral_core::frames::callback::CallbackFrame;
use euhedral_core::frames::collection::CollectionFrame;
use euhedral_core::frames::dummy::DummyFrame;
use euhedral_core::frames::once::OnceFrame;
use euhedral_core::frames::pipeline::{CpuReader, PipelineFrame};
use euhedral_core::frames::runnable::RunnableFrame;
use euhedral_core::frames::step::Stepper;
use euhedral_core::frames::{FrameBox, FrameHeader, TypedFrame};
use euhedral_core::generics::cloneable::CloneableObject;
use euhedral_core::generics::downstream_slot::DownstreamSlot;
use euhedral_core::generics::drain_count::{
    DrainCount as ModuleDrainCount, RetireOutcome as ModuleRetireOutcome,
};
use euhedral_core::generics::executor::AbstractExecutor;
use euhedral_core::generics::key_slot::KeySlot;
use euhedral_core::generics::lattice::LatticeSource;
use euhedral_core::generics::source_cell::SourceCell;
use euhedral_core::generics::{DrainCount, FrameSink, RetireOutcome};
use euhedral_core::impls::base_cloneable::BaseCloneableObject;
use euhedral_core::impls::default_executor::DefaultExecutor;
use euhedral_core::impls::frame_factory::FrameFactory;
use euhedral_core::impls::frame_manager::FrameManager;
use euhedral_core::ingest::array::ArrayIngestSink;
use euhedral_core::ingest::dead_letter::DeadLetterReason;
use euhedral_core::ingest::pipeline_runner::PipelineControl;
use euhedral_core::ingest::queue::DEFAULT_CHUNK;
use euhedral_core::ingest::single_use::SingleUseSource;
use euhedral_core::metrics::flow::{FlowStats, PublishedFlow};
use euhedral_core::metrics::histogram::Histogram;
use euhedral_core::metrics::registry::{Meter, MeterSource, MeterValue, MetricsRegistry};
use euhedral_core::metrics::{
    CacheMetrics, ExecutionMetrics, FRAMES_SUFFIX, MetricsConfig, ServiceTimeSink, time_execute,
};
use euhedral_core::utils::average_flow::AverageFlow;
use euhedral_core::utils::flow_context::FlowContext;
use euhedral_core::utils::flow_recorder::FlowRecorder;
use euhedral_core::utils::random;
use euhedral_core::utils::stop_watch::StopWatch;
use euhedral_core::utils::task_pool::TaskPool;
use euhedral_hardware_utils::topology::{CpuInfo, Topology};
use euhedral_hardware_utils::util::CpuSet;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Weak, mpsc};
use std::time::Duration;

const HANG_GUARD: Duration = Duration::from_secs(10);

#[test]
fn metrics_extension_points_register_record_and_remove() {
    struct CustomSource {
        name: Arc<str>,
        value: AtomicUsize,
    }

    impl MeterSource for CustomSource {
        fn collect(&self, out: &mut Vec<Meter>) {
            out.push(Meter {
                name: Arc::clone(&self.name),
                core: 0,
                cpu: 1,
                value: MeterValue::Counter(self.value.load(Ordering::Acquire) as u64),
            });
        }
    }

    let registry = MetricsRegistry::new();
    let custom = Arc::new(CustomSource {
        name: Arc::from("custom.meter"),
        value: AtomicUsize::new(7),
    });
    let weak: Weak<dyn MeterSource> = Arc::downgrade(&custom) as Weak<dyn MeterSource>;
    registry.register(weak);
    assert_eq!(registry.len(), 1);

    let snap = registry.snapshot();
    assert_eq!(snap.get("custom.meter", 1).unwrap().counter(), Some(7));

    registry.remove(Arc::as_ptr(&custom).cast::<()>());
    assert!(registry.is_empty());

    let cfg = MetricsConfig::default()
        .with_prefix("testapp")
        .with_registry(Some(Arc::clone(&registry)));
    assert_eq!(cfg.prefix(), "testapp");
    assert!(cfg.registry().is_some());

    let frag_cfg = FragmentConfig::default().with_metrics("frag", Arc::clone(&registry));
    assert_eq!(frag_cfg.metrics().prefix(), "frag");
    let cache_cfg = CacheConfig::default();
    assert_eq!(
        cache_cfg.metrics().prefix(),
        euhedral_core::metrics::DEFAULT_PREFIX
    );

    let exec_metrics = ExecutionMetrics::new(&cfg, 0, 0).expect("registry is present");
    let inner_metrics = ExecutionMetrics::new(&cfg, 0, 1).expect("registry is present");
    assert!(Arc::ptr_eq(exec_metrics.registry(), &registry));
    exec_metrics.record_frames(3);
    exec_metrics.record_frames(u64::MAX);
    exec_metrics.record_service_time(Duration::from_nanos(250));
    exec_metrics.report_throughput(0.001);
    let stats = FlowStats {
        average: 10.0,
        standard_deviation: 1.0,
        trend: 0.5,
        min: 5.0,
        max: 20.0,
    };
    exec_metrics.publish_service_time(&stats);
    exec_metrics.publish_throughput(&stats);

    // Nested ServiceTimeSink installs record into the inner sink while active and restore the
    // outer sink when the inner guard drops.
    {
        let _outer = ServiceTimeSink::install(Arc::clone(&exec_metrics));
        assert_eq!(time_execute(|| 123u32), 123);
        {
            let _inner = ServiceTimeSink::install(Arc::clone(&inner_metrics));
            assert_eq!(time_execute(|| 456u32), 456);
        }
        assert_eq!(time_execute(|| 789u32), 789);
    }
    let (timed_count, timed_sum) = exec_metrics.service_time_totals();
    assert_eq!(timed_count, 3);
    assert!(timed_sum >= 250.0);
    let (inner_count, _) = inner_metrics.service_time_totals();
    assert_eq!(inner_count, 1);

    let mut meters = Vec::new();
    exec_metrics.collect(1, &mut meters);
    assert_eq!(meters.len(), 6);
    assert_eq!(
        meters
            .iter()
            .find(|m| m.name.ends_with(FRAMES_SUFFIX))
            .and_then(Meter::counter),
        Some(u64::MAX),
        "record_frames must saturate at u64::MAX"
    );

    let cache_metrics = CacheMetrics::new(&cfg, 0, 0).expect("registry is present");
    assert!(Arc::ptr_eq(cache_metrics.registry(), &registry));
    cache_metrics.record_cap_factor(0.75);
    let mut cache_meters = Vec::new();
    cache_metrics.collect(5, &mut cache_meters);
    assert_eq!(cache_meters.len(), 2);

    let flow = PublishedFlow::default();
    assert!(flow.read().is_none());
    flow.publish(&stats);
    assert_eq!(flow.read(), Some(stats));

    let hist = Histogram::new();
    hist.record_owned(10.0);
    hist.record_owned(30.0);
    assert_eq!(hist.totals(), (2, 40.0));
}

#[test]
fn control_plane_countdown_decision_tree_participation_and_locality() {
    const {
        assert!(EXPENSIVE_BODY_WEIGHT == 288);
        assert!(DIRECT_EXECUTION_BODY_WEIGHT == 272);
    }

    // Zero count fires immediately; extra ticks do not underflow or fire twice.
    let immediate = Arc::new(AtomicUsize::new(0));
    let immediate_c = Arc::clone(&immediate);
    let zero = Countdown::new(
        0,
        Box::new(move || {
            immediate_c.fetch_add(1, Ordering::SeqCst);
        }),
    );
    assert_eq!(immediate.load(Ordering::SeqCst), 1);
    zero.tick();
    assert_eq!(immediate.load(Ordering::SeqCst), 1);

    let fired = Arc::new(AtomicUsize::new(0));
    let fired_c = Arc::clone(&fired);
    let cd = Countdown::new(
        2,
        Box::new(move || {
            fired_c.fetch_add(1, Ordering::SeqCst);
        }),
    );
    cd.tick();
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    cd.tick();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    cd.tick();
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    let view = Arc::new(BodyCostView::new());
    assert!(!view.has_history());
    let mut cost = BodyCost::publishing_to(Arc::clone(&view));
    cost.calibrate(Duration::from_micros(50));
    for _ in 0..32 {
        cost.record(Duration::from_nanos(100));
    }
    assert!(cost.has_history());
    assert_eq!(cost.estimate_ns(), 100.0);
    assert!(view.has_history());
    assert_eq!(view.estimate_ns(), 100.0);

    let mut tree = DecisionTree::with_thresholds(
        IdlePolicy::default(),
        BodyCost::default(),
        Duration::from_micros(50),
        Duration::from_micros(10),
    );
    assert_eq!(tree.batch_size(), 2);
    assert_eq!(tree.service_time_ns(), 0.0);
    assert_eq!(
        tree.select_path(0, 1, 2, 0),
        ExecutionPath::Direct,
        "direct before body-cost history"
    );
    assert!(!tree.should_idle(0, 0, 2, Some(2)));
    let _ = tree.timed_body(|| 1u8);
    let _ = tree.body_cost();
    let _ = tree.body_cost_mut();
    let _ = tree.idle_policy();
    tree.record_execution(Duration::from_nanos(1000), 10);
    assert!(tree.service_time_ns() > 0.0);
    assert!(tree.complete_batch(64) >= 2);
    tree.reset();
    assert_eq!(tree.batch_size(), 2);

    let score = participation::score(2, 1, 4, 500.0, 0.5);
    assert!(score.is_finite());
    let _ = participation::should_idle(2, 1, 4, 500.0, 0.5);

    let mut header = FrameHeader::new(7);
    header.set_origin(Some(CpuInfo {
        cpu: 0,
        core: 0,
        socket: 0,
    }));
    header.set_routing_policy(RoutingPolicy::CacheLocal);
    let frame = FrameBox::new(header, DummyFrame);
    assert!(locality_allows(&frame, (0, 0), None));
    assert!(!locality_allows(&frame, (1, 0), None));
}

#[test]
fn flow_control_router_edge_handles_and_claim_public_api() {
    let registry = UpstreamRegistry::with_topology(2, CpuSet::range(0, 2));

    // Verify wake_epoch and wake_workers are public on UpstreamRegistry (taking &self).
    let _: fn(&UpstreamRegistry) -> u64 = UpstreamRegistry::wake_epoch;
    let _: fn(&UpstreamRegistry) = UpstreamRegistry::wake_workers;
    let epoch_before = registry.wake_epoch();
    registry.wake_workers();
    assert_eq!(registry.wake_epoch(), epoch_before + 1);

    // Register current thread as worker so view_handle and thread_queue_handle both resolve.
    registry.register();
    let view_handle: ViewHandle = registry.view_handle().expect("registered worker has view");
    view_handle.refresh();
    let queue_handle: ThreadQueueHandle = registry
        .thread_queue_handle()
        .expect("registered worker has queue handle");
    assert_eq!(
        queue_handle.with(|q| q.contention_evidence_count()),
        Some(0)
    );
    registry.remove_thread();

    let key_a = ClaimKey::new();
    let key_b = ClaimKey::default();
    let claim_a = key_a.mint();
    let claim_b = key_b.mint();
    assert!(key_a.owns(&claim_a));
    assert!(!key_a.owns(&claim_b));
    assert!(key_b.owns(&claim_b));
    assert!(!key_b.owns(&claim_a));

    let vertex = LatticeVertex::with_router(&registry, "custom", 2, Router::ByHash, None);
    assert_eq!(vertex.name(), "custom");

    // Verify LatticeEdge::for_node is callable for custom LatticeNode implementations.
    struct CustomNode {
        edge: LatticeEdge,
    }
    impl LatticeNode for CustomNode {
        fn edge(&self) -> &LatticeEdge {
            &self.edge
        }
        fn push(&self, frame: FrameBox) {
            self.edge.push_downstream(frame);
        }
        fn on_error(&self, _error: euhedral_core::frames::Failure) {}
        fn close(&self) {
            self.edge.close_edge();
        }
        fn is_closed(&self) -> bool {
            self.edge.is_edge_closed()
        }
    }
    let node = Arc::new_cyclic(|this: &Weak<CustomNode>| CustomNode {
        edge: LatticeEdge::for_node(
            &registry,
            Arc::new(AtomicBool::new(false)),
            this.clone() as Weak<dyn LatticeNode>,
        ),
    });
    assert!(!node.is_closed());
    node.close();
    assert!(node.is_closed());
}

#[test]
fn utils_random_task_pool_stop_watch_frame_factory_and_ingest_defaults() {
    const {
        assert!(DEFAULT_CHUNK > 0);
    }

    let a = random::next_u64();
    let b = random::next_u64();
    assert_ne!(a, b);

    // TaskPool with threads == 0 clamps to 1 worker and runs submitted tasks.
    let pool = TaskPool::new("public-pool", 0);
    assert!(format!("{pool:?}").contains("TaskPool"));
    let (tx, rx) = mpsc::channel();
    assert!(pool.execute(move || tx.send(77u32).unwrap()).is_ok());
    assert_eq!(rx.recv_timeout(HANG_GUARD).unwrap(), 77);
    pool.shutdown();
    let inline = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&inline);
    pool.execute_or_run(move || flag.store(true, Ordering::SeqCst));
    assert!(inline.load(Ordering::SeqCst));

    // NUL byte in thread name fails closed without panicking.
    let closed_pool = TaskPool::new("bad\0pool", 1);
    assert!(closed_pool.execute(|| {}).is_err());

    let mut watch = StopWatch::with_interval(NonZeroU64::new(2).unwrap());
    assert!(!watch.try_skip());
    watch.start();
    let _ = watch.stop();
    assert!(watch.try_skip());
    assert!(!watch.try_skip());

    let mut header = FrameHeader::new(10);
    assert!(header.is_ordered());
    header.set_routing_hash(20);
    assert!(!header.is_ordered());
    assert_eq!(header.routing_hash(), 20);

    let origin = CpuInfo {
        cpu: 1,
        core: 0,
        socket: 0,
    };
    let mut factory = FrameFactory::with_origin(
        Some(origin),
        |id, _: ()| TypedFrame::new(FrameHeader::new(id), DummyFrame),
        |_, _| {},
    );
    assert_eq!(factory.origin(), Some(origin));
    let frame = factory.create(());
    assert_eq!(frame.header().origin(), Some(origin));

    // PipelineBuilder::compose / compose_reading with CpuReader.
    struct DummySink;
    impl FrameSink for DummySink {
        fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
            Err(frame)
        }
    }
    fn fixed_cpu() -> Option<CpuInfo> {
        Some(CpuInfo {
            cpu: 0,
            core: 0,
            socket: 0,
        })
    }
    let reader: CpuReader = fixed_cpu;
    let sink: Arc<dyn FrameSink> = Arc::new(DummySink);
    let kill = Arc::new(AtomicBool::new(false));
    let builder = PipelineFrame::<u32>::builder().fan_out(|v| v + 1);
    let _pool_a = builder.compose(Arc::clone(&sink), |_| {}, false, Arc::clone(&kill));
    let _pool_b = builder.compose_reading(sink, |_| {}, true, kill, reader);

    // Unstarted fragment's await_executors returns true immediately; unstarted shard is not running.
    let topology = Topology::system().clone();
    let registry = UpstreamRegistry::new();
    let dir = CacheDirectory::new(Arc::clone(&registry), topology.clone());
    let first_core = topology.core_infos().first().expect("host has a core");
    let clone_cfg = CloneConfig::new("frag", first_core.core, first_core.cpus.clone())
        .with_cache_directory(Arc::clone(&dir));
    let fragment = ControlPlaneFragment::new(&FragmentConfig::default(), &clone_cfg).unwrap();
    assert!(fragment.await_executors(Duration::ZERO));
    let cache = fragment.cache();
    registry.register();
    let queue_handle = registry
        .thread_queue_handle()
        .expect("registered worker has queue handle");
    assert_eq!(
        queue_handle.with(|q| {
            let pulled = cache.upstream_pull_on(q, |_| {}, 0);
            cache.request_on(q, 0);
            pulled
        }),
        Some(0)
    );
    registry.remove_thread();

    let shard = ControlPlaneShard::new(
        &dir,
        first_core.socket,
        "shard",
        Arc::new(BaseCloneableObject::new(
            FragmentConfig::default(),
            DefaultExecutor::new(),
        )),
        Duration::from_secs(1),
        topology.core_count(),
    );
    assert!(!shard.is_running());
    let shard_epoch = dir.registry().wake_epoch();
    shard.wake();
    assert_eq!(dir.registry().wake_epoch(), shard_epoch + 1);

    // Verify DeepIdlePolicy and ControlPlaneLattice::wake are public.
    let policy = IdlePolicy::default().with_deep_idle(DeepIdlePolicy::ExternalWake {
        after: Duration::from_millis(5),
    });
    assert_eq!(
        policy.deep_idle(),
        DeepIdlePolicy::ExternalWake {
            after: Duration::from_millis(5),
        }
    );
    let _: fn(&ControlPlaneLattice) = ControlPlaneLattice::wake;

    // Confirm remaining newly public module paths resolve cleanly.
    let _ = std::any::type_name::<(
        FixedTiming,
        LatticeConfig,
        CloneLivenessRegistry,
        ControlPlaneCache,
        ControlPlaneLattice,
        ControlPlaneShard,
        PlacementPicker<()>,
        LatticeHotReceiver<()>,
        LatticeHotSource,
        Placement,
        PullBucketDivisionMode,
        ArrayFrame,
        BenchmarkFrame,
        CallbackFrame<u8, u8>,
        CollectionFrame<Vec<FrameBox>>,
        OnceFrame<fn(bool)>,
        RunnableFrame,
        DownstreamSlot,
        KeySlot<u64>,
        SourceCell<u8>,
        BaseCloneableObject<DefaultExecutor>,
        FrameManager<u8, DummyFrame>,
        ArrayIngestSink,
        DeadLetterReason,
        PipelineControl,
        SingleUseSource,
        AverageFlow,
        FlowContext,
        FlowRecorder,
    )>();
    fn assert_executor<E: AbstractExecutor>() {}
    fn _check_step_module<S: Stepper>(_: euhedral_core::frames::step::NextStep<S>) {}
    assert_executor::<DefaultExecutor>();
    let _ = std::any::type_name::<(&dyn CloneableObject, &dyn LatticeSource)>();
}

#[test]
fn drain_count_public_api_covers_follow_up_and_drain_outcomes() {
    let count: ModuleDrainCount = DrainCount::new();
    assert_eq!(count.live(), 0);
    assert!(!count.is_closed());
    assert!(!count.is_drained());
    let empty: ModuleRetireOutcome = count.retire();
    assert_eq!(empty, RetireOutcome::Empty);

    assert!(count.admit());
    assert!(!count.close());
    assert!(count.is_closed());
    assert!(!count.is_drained());
    assert!(!count.admit());
    assert!(count.admit_follow_up());
    assert_eq!(count.live(), 2);
    assert_eq!(count.retire(), RetireOutcome::Live);
    assert_eq!(count.retire(), RetireOutcome::Drained);
    assert!(count.is_drained());
    assert!(!count.admit_follow_up());
}
