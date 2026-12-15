//! Public-API tests for `euhedral-graph` modules, defaults, containers, helpers, and extension points.

use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader, OnceFrame, TypedFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::{DefaultExecutor, FrameFactory};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_graph::graph_work_pool::TrackedWorkPool as ModuleTrackedWorkPool;
use euhedral_graph::host_completion::{
    HostCompletion as ModuleHostCompletion, HostFire as ModuleHostFire,
};
use euhedral_graph::lanes::merge_marker as module_merge_marker;
use euhedral_graph::stage_graph::{
    DEFAULT_POOLED_FRAMES as MODULE_POOLED_FRAMES, DEFAULT_POOLED_RUNS as MODULE_POOLED_RUNS,
    GateSource as ModuleGateSource, GateTarget as ModuleGateTarget,
};
use euhedral_graph::work_pool::pool::{
    DEFAULT_CHUNK as MODULE_DEFAULT_CHUNK, WorkPool as ModuleWorkPool,
    WorkPoolSpec as ModuleWorkPoolSpec,
};
use euhedral_graph::work_pool::source::{
    WorkSource as ModuleWorkSource, WorkSourceSpec as ModuleWorkSourceSpec,
};
use euhedral_graph::work_pool::waiting::{
    Deferrable as ModuleDeferrable, Deferred as ModuleDeferred, Wait as ModuleWait,
};
use euhedral_graph::{
    Clock, ControlError, DEFAULT_CHUNK, DEFAULT_POOLED_FRAMES, DEFAULT_POOLED_RUNS,
    DEFAULT_RETRY_BACKSTOP, Deferrable, Deferred, EdgeKind, ExternalEdge, Gate, GateRef,
    GateSource, GateTarget, GraphError, GraphRuntime, HostCompletion, HostFire, LaneId, LanePool,
    Marker, QuantumOutcome, QueueId, Stage, StageCx, StageError, StageGraph, StageGraphSpec,
    StageId, StageSpec, Submitted, Timeline, TrackedWorkPool, Wait, WorkPool, WorkPoolSpec,
    WorkSource, WorkSourceSpec, merge_marker,
};

#[derive(Debug)]
struct StubLane {
    id: QueueId,
    completed: AtomicU64,
}

impl StubLane {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            id: QueueId::next(),
            completed: AtomicU64::new(0),
        })
    }
}

impl Timeline for StubLane {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        self.completed.load(Ordering::Acquire)
    }

    fn name(&self) -> &str {
        "stub"
    }
}

#[derive(Default)]
struct NoopReceiver;

impl LatticeTerminal for NoopReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for NoopReceiver {
    fn push(&self, _frame: FrameBox) {}
    fn on_complete(&self) {}
    fn on_error(&self, _error: Failure) {}
}

#[derive(Debug)]
struct WaitFrame {
    id: u64,
    wait: Option<Wait>,
    ready: Arc<AtomicBool>,
    ready_at: Option<Instant>,
    stranded_panic: bool,
    stranded_count: Option<Arc<AtomicUsize>>,
    dropped_count: Option<Arc<AtomicUsize>>,
}

impl Frame for WaitFrame {}

impl Deferrable for WaitFrame {
    fn wait(&self) -> Option<Wait> {
        self.wait
    }

    fn is_ready(&self, now: Instant) -> bool {
        if let Some(at) = self.ready_at {
            return now >= at;
        }
        self.ready.load(Ordering::Acquire)
    }

    fn stranded(&mut self) {
        if let Some(counter) = &self.stranded_count {
            counter.fetch_add(1, Ordering::SeqCst);
        }
        if self.stranded_panic {
            panic!("stranded panicked");
        }
    }
}

impl Drop for WaitFrame {
    fn drop(&mut self) {
        if let Some(counter) = &self.dropped_count {
            counter.fetch_add(1, Ordering::SeqCst);
        }
    }
}

fn timeline_frame(
    id: u64,
    timeline: usize,
    marker: u64,
    ready: Arc<AtomicBool>,
    kill: Option<Arc<AtomicBool>>,
) -> TypedFrame<WaitFrame> {
    TypedFrame::new(
        FrameHeader::with_kill_switch(id, kill),
        WaitFrame {
            id,
            wait: Some(Wait::Timeline { timeline, marker }),
            ready,
            ready_at: None,
            stranded_panic: false,
            stranded_count: None,
            dropped_count: None,
        },
    )
}

fn deadline_frame(id: u64, at: Instant, kill: Option<Arc<AtomicBool>>) -> TypedFrame<WaitFrame> {
    TypedFrame::new(
        FrameHeader::with_kill_switch(id, kill),
        WaitFrame {
            id,
            wait: Some(Wait::Until(at)),
            ready: Arc::new(AtomicBool::new(false)),
            ready_at: Some(at),
            stranded_panic: false,
            stranded_count: None,
            dropped_count: None,
        },
    )
}

#[test]
fn deferred_valid_waits_refusals_release_sweep_and_drain() {
    let mut deferred = Deferred::<WaitFrame>::new(2);
    assert_eq!(deferred.timelines(), 2);
    assert!(deferred.is_empty());
    assert!(format!("{deferred:?}").contains("timelines: 2"));

    let dropped = Arc::new(AtomicUsize::new(0));
    let mut out_of_range = TypedFrame::new(
        FrameHeader::new(99),
        WaitFrame {
            id: 99,
            wait: Some(Wait::Timeline {
                timeline: 2,
                marker: 1,
            }),
            ready: Arc::new(AtomicBool::new(false)),
            ready_at: None,
            stranded_panic: false,
            stranded_count: None,
            dropped_count: Some(dropped.clone()),
        },
    );
    let refused = deferred
        .defer(
            out_of_range,
            Wait::Timeline {
                timeline: 2,
                marker: 1,
            },
        )
        .expect_err("timeline index == timelines must be refused");
    assert_eq!(refused.id, 99);
    assert!(refused.is_alive());
    assert_eq!(dropped.load(Ordering::SeqCst), 0);
    assert!(deferred.is_empty());
    out_of_range = refused;
    let refused = deferred
        .defer(
            out_of_range,
            Wait::Timeline {
                timeline: 100,
                marker: 1,
            },
        )
        .expect_err("timeline index > timelines must be refused");
    assert_eq!(refused.id, 99);
    assert_eq!(dropped.load(Ordering::SeqCst), 0);
    drop(refused);
    assert_eq!(dropped.load(Ordering::SeqCst), 1);

    // Zero-timeline container refuses every timeline wait but still accepts deadlines.
    let mut zero_timelines = Deferred::<WaitFrame>::new(0);
    assert_eq!(zero_timelines.timelines(), 0);
    let now = Instant::now();
    assert!(
        zero_timelines
            .defer(
                timeline_frame(1, 0, 1, Arc::new(AtomicBool::new(false)), None),
                Wait::Timeline {
                    timeline: 0,
                    marker: 1,
                },
            )
            .is_err()
    );
    assert!(
        zero_timelines
            .defer(deadline_frame(2, now, None), Wait::Until(now))
            .is_ok()
    );
    assert!(!zero_timelines.is_empty());

    // Timeline and deadline ordering, readiness, limit, stop, and sweep_killed.
    let ready_t0 = Arc::new(AtomicBool::new(false));
    let ready_t1 = Arc::new(AtomicBool::new(true));
    let kill_below = Arc::new(AtomicBool::new(false));

    let f_t0_live = timeline_frame(10, 0, 1, ready_t0.clone(), None);
    let f_t0_killed = timeline_frame(11, 0, 2, ready_t0.clone(), Some(kill_below.clone()));
    let f_t1_ready = timeline_frame(20, 1, 1, ready_t1.clone(), None);
    let f_dl_early = deadline_frame(30, now + Duration::from_secs(1), None);
    let f_dl_late = deadline_frame(31, now + Duration::from_secs(5), None);

    deferred
        .defer(
            f_t0_live,
            Wait::Timeline {
                timeline: 0,
                marker: 1,
            },
        )
        .unwrap();
    deferred
        .defer(
            f_t0_killed,
            Wait::Timeline {
                timeline: 0,
                marker: 2,
            },
        )
        .unwrap();
    deferred
        .defer(
            f_t1_ready,
            Wait::Timeline {
                timeline: 1,
                marker: 1,
            },
        )
        .unwrap();
    deferred
        .defer(f_dl_early, Wait::Until(now + Duration::from_secs(1)))
        .unwrap();
    deferred
        .defer(f_dl_late, Wait::Until(now + Duration::from_secs(5)))
        .unwrap();
    assert!(!deferred.is_empty());

    // Release with limit 1 takes only the ready timeline frame (id 20).
    let mut emitted = Vec::new();
    let (count, stopped) = deferred.release(
        now,
        1,
        false,
        |_| false,
        |frame| emitted.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
    );
    assert_eq!((count, stopped), (1, false));
    assert_eq!(emitted, [20]);

    // Kill frame 11 below live unready top (frame 10): sweep_killed = false does not release it.
    kill_below.store(true, Ordering::Release);
    emitted.clear();
    let (count, stopped) = deferred.release(
        now,
        10,
        false,
        |_| false,
        |frame| emitted.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
    );
    assert_eq!((count, stopped), (0, false));
    assert!(emitted.is_empty());

    // sweep_killed = true with stop matching id 11 stops without removing it.
    let (count, stopped) = deferred.release(
        now,
        10,
        true,
        |frame| frame.downcast_ref::<WaitFrame>().unwrap().id == 11,
        |frame| emitted.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
    );
    assert_eq!((count, stopped), (0, true));
    assert!(emitted.is_empty());

    // sweep_killed = true with no stop sweeps id 11 while keeping live unready id 10.
    let (count, stopped) = deferred.release(
        now,
        10,
        true,
        |_| false,
        |frame| emitted.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
    );
    assert_eq!((count, stopped), (1, false));
    assert_eq!(emitted, [11]);

    // Advance time past early deadline: stop predicate stops before id 30.
    emitted.clear();
    let later = now + Duration::from_secs(2);
    let (count, stopped) = deferred.release(
        later,
        10,
        false,
        |frame| frame.downcast_ref::<WaitFrame>().unwrap().id == 30,
        |frame| emitted.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
    );
    assert_eq!((count, stopped), (0, true));

    // Without stop, id 30 is released while id 31 (5s) and id 10 (unready) stay held.
    let (count, stopped) = deferred.release(
        later,
        10,
        false,
        |_| false,
        |frame| emitted.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
    );
    assert_eq!((count, stopped), (1, false));
    assert_eq!(emitted, [30]);

    // drain_all empties remaining timeline (10) and deadline (31) frames.
    let mut drained = Vec::new();
    deferred.drain_all(|frame| drained.push(frame.id));
    drained.sort_unstable();
    assert_eq!(drained, [10, 31]);
    assert!(deferred.is_empty());
}

#[test]
fn public_modules_defaults_and_accessors_work() {
    assert_eq!(DEFAULT_CHUNK, MODULE_DEFAULT_CHUNK);
    assert_eq!(DEFAULT_POOLED_RUNS, MODULE_POOLED_RUNS);
    assert_eq!(DEFAULT_POOLED_FRAMES, MODULE_POOLED_FRAMES);
    const {
        assert!(DEFAULT_CHUNK > 0);
        assert!(DEFAULT_POOLED_RUNS > 0);
        assert!(DEFAULT_POOLED_FRAMES > 0);
    }

    // Verify module re-exports match crate-root types.
    let (hc, hf): (ModuleHostCompletion, ModuleHostFire) = HostCompletion::new();
    let (_hc2, _hf2): (HostCompletion, HostFire) = (hc, hf);
    let _: ModuleDeferred<WaitFrame> = Deferred::new(1);
    let _: ModuleWait = Wait::Until(Instant::now());
    fn _assert_deferrable<T: ModuleDeferrable>() {}
    _assert_deferrable::<WaitFrame>();

    let kill_switch = Arc::new(AtomicBool::new(false));
    let spec: ModuleWorkPoolSpec<u64, WaitFrame> =
        WorkPoolSpec::new(4, 1, Clock::wall(), |_recycler| {
            FrameFactory::new(
                |id, data| {
                    TypedFrame::new(
                        FrameHeader::new(id),
                        WaitFrame {
                            id: data,
                            wait: None,
                            ready: Arc::new(AtomicBool::new(true)),
                            ready_at: None,
                            stranded_panic: false,
                            stranded_count: None,
                            dropped_count: None,
                        },
                    )
                },
                |data, frame| frame.id = data,
            )
        })
        .with_chunk_size(DEFAULT_CHUNK)
        .with_kill_switch(kill_switch.clone());

    let pool: ModuleWorkPool<u64, WaitFrame> = WorkPool::unattached(spec).unwrap();
    let tracked: ModuleTrackedWorkPool<u64, WaitFrame> = TrackedWorkPool::new(pool);

    assert!(Arc::ptr_eq(
        tracked.pool().kill_switch().expect("kill switch set"),
        &kill_switch
    ));
    assert!(!tracked.is_closing());
    assert!(tracked.admit_follow_up());
    assert_eq!(tracked.live(), 1);
    assert!(tracked.retire());
    assert_eq!(tracked.live(), 0);

    let frame = tracked.take_frame(77);
    let hash = frame.header().routing_hash();
    let partition = tracked.pool().partition_for_hash(hash);
    assert!(partition < tracked.sources().len());
    tracked.offer_by_hash(frame).unwrap();

    // The frame lands in the exact partition returned by partition_for_hash.
    let mut pulled = Vec::new();
    tracked.sources()[partition].pull(
        &mut |frame| pulled.push(frame.downcast_ref::<WaitFrame>().unwrap().id),
        &mut |_| false,
        10,
    );
    assert_eq!(pulled, [77]);

    // WorkSource::is_admission_closed across open, graceful drain, and forced close.
    let source_spec: ModuleWorkSourceSpec =
        WorkSourceSpec::new(1, Clock::wall()).with_chunk_size(DEFAULT_CHUNK);
    let source: ModuleWorkSource<WaitFrame> = WorkSource::new(source_spec).unwrap();
    assert!(!source.is_admission_closed());
    source
        .offer(TypedFrame::new(
            FrameHeader::new(1),
            WaitFrame {
                id: 1,
                wait: None,
                ready: Arc::new(AtomicBool::new(true)),
                ready_at: None,
                stranded_panic: false,
                stranded_count: None,
                dropped_count: None,
            },
        ))
        .unwrap();
    source.complete_gracefully();
    assert!(!source.is_admission_closed());
    assert_eq!(source.pull(&mut drop, &mut |_| false, 10), 1);
    assert!(!source.is_admission_closed());
    assert_eq!(source.pull(&mut drop, &mut |_| false, 10), 0);
    assert!(source.is_admission_closed());

    let forced_source: WorkSource<WaitFrame> =
        WorkSource::new(WorkSourceSpec::new(0, Clock::wall())).unwrap();
    assert!(!forced_source.is_admission_closed());
    forced_source.close();
    assert!(forced_source.is_admission_closed());

    // StageGraph::is_complete across open, complete(), and complete_gracefully().
    struct DoneStage;
    impl Stage<u64> for DoneStage {
        fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    let lanes = Arc::new(LanePool::new(vec![StubLane::new() as Arc<dyn Timeline>]).unwrap());
    let mut graph_spec = StageGraphSpec::new();
    graph_spec.set_pooled_runs(DEFAULT_POOLED_RUNS);
    graph_spec.set_pooled_frames(DEFAULT_POOLED_FRAMES);
    graph_spec.stage(StageSpec {
        name: "done",
        lanes: Vec::new(),
    });
    let runtime = GraphRuntime {
        lanes: lanes.clone(),
        clock: Clock::wall(),
        retries: Arc::default(),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    };

    let graph = StageGraph::new_unattached(
        graph_spec.clone(),
        vec![Arc::new(DoneStage) as Arc<dyn Stage<u64>>],
        runtime.clone(),
        |_: u64, _: QuantumOutcome| {},
    )
    .unwrap();
    assert!(!graph.is_complete());
    graph.complete();
    assert!(graph.is_complete());

    let graceful = StageGraph::new_unattached(
        graph_spec,
        vec![Arc::new(DoneStage) as Arc<dyn Stage<u64>>],
        runtime,
        |_: u64, _: QuantumOutcome| {},
    )
    .unwrap();
    assert!(!graceful.is_complete());
    graceful.complete_gracefully();
    let src = graceful.source().unwrap();
    src.pull(&mut drop, &mut |_| false, 16);
    assert!(graceful.is_complete());
}

#[test]
fn lane_pool_contains_marker_and_merge_marker_work() {
    let lane0 = StubLane::new();
    let lane1 = StubLane::new();
    let foreign_queue = QueueId::next();
    let pool = LanePool::new(vec![
        lane0.clone() as Arc<dyn Timeline>,
        lane1.clone() as Arc<dyn Timeline>,
    ])
    .unwrap();

    assert!(pool.contains_marker(Marker::new(lane0.id(), LaneId(0), 5)));
    assert!(pool.contains_marker(Marker::new(lane1.id(), LaneId(1), 99)));
    assert!(!pool.contains_marker(Marker::new(foreign_queue, LaneId(0), 5)));
    assert!(!pool.contains_marker(Marker::new(lane0.id(), LaneId(1), 5)));
    assert!(!pool.contains_marker(Marker::new(lane0.id(), LaneId(2), 5)));

    let mut markers = Vec::new();
    let m0_a = Marker::new(lane0.id(), LaneId(0), 3);
    let m0_higher = Marker::new(lane0.id(), LaneId(0), 7);
    let m0_lower = Marker::new(lane0.id(), LaneId(0), 2);
    let m1 = Marker::new(lane1.id(), LaneId(1), 4);
    let m0_foreign = Marker::new(foreign_queue, LaneId(0), 1);

    merge_marker(&mut markers, m0_a);
    module_merge_marker(&mut markers, m0_higher);
    merge_marker(&mut markers, m0_lower);
    merge_marker(&mut markers, m1);
    merge_marker(&mut markers, m0_foreign);

    assert_eq!(markers, vec![m0_higher, m1, m0_foreign]);
}

#[test]
fn custom_stage_runner_gate_and_context_extension_points() {
    #[derive(Default)]
    struct RecordingTarget {
        releases: AtomicUsize,
        last_release_stage: AtomicUsize,
        fails: AtomicUsize,
        last_fail_stage: AtomicUsize,
        last_fail_corrupt: AtomicBool,
        last_fail_fatal: AtomicBool,
    }

    impl GateTarget for RecordingTarget {
        fn release_gate(self: Arc<Self>, stage: StageId) {
            self.last_release_stage.store(stage.0, Ordering::SeqCst);
            self.releases.fetch_add(1, Ordering::SeqCst);
        }

        fn fail_gate(self: Arc<Self>, stage: StageId, error: StageError) {
            self.last_fail_stage.store(stage.0, Ordering::SeqCst);
            match error {
                StageError::Corrupt(_) => self.last_fail_corrupt.store(true, Ordering::SeqCst),
                StageError::Fatal(_) => self.last_fail_fatal.store(true, Ordering::SeqCst),
                _ => {}
            }
            self.fails.fetch_add(1, Ordering::SeqCst);
        }
    }

    struct RecordingSource {
        target: Arc<RecordingTarget>,
        hold_gate_calls: AtomicUsize,
        hold_gate_in_run_calls: AtomicUsize,
    }

    impl GateSource for RecordingSource {
        fn hold_gate(&self, stage: StageId) -> Gate {
            self.hold_gate_calls.fetch_add(1, Ordering::SeqCst);
            Gate::from_target(self.target.clone(), stage)
        }

        fn hold_gate_in_run(&self, stage: StageId) -> Gate {
            self.hold_gate_in_run_calls.fetch_add(1, Ordering::SeqCst);
            Gate::from_target(self.target.clone(), stage)
        }
    }

    fn _assert_module_traits<T: ModuleGateTarget, S: ModuleGateSource>() {}
    _assert_module_traits::<RecordingTarget, RecordingSource>();

    let lane0 = StubLane::new();
    let lanes = LanePool::new(vec![lane0.clone() as Arc<dyn Timeline>]).unwrap();
    let target = Arc::new(RecordingTarget::default());
    let source = RecordingSource {
        target: target.clone(),
        hold_gate_calls: AtomicUsize::new(0),
        hold_gate_in_run_calls: AtomicUsize::new(0),
    };

    // Out-of-range lane is refused with Err(ControlError::Invalid(_)), never panicking.
    let held = AtomicBool::new(false);
    let err = StageCx::new(StageId(3), Some(LaneId(1)), &[], &lanes, &source, &held)
        .expect_err("out-of-range lane must be refused");
    assert!(matches!(err, ControlError::Invalid(_)));

    // None lane succeeds with lane_handle() == None.
    let host_cx = StageCx::new(StageId(4), None, &[], &lanes, &source, &held).unwrap();
    assert_eq!(host_cx.stage, StageId(4));
    assert_eq!(host_cx.lane, None);
    assert!(host_cx.lane_handle().is_none());

    // Valid lane succeeds with lane_handle() matching lane0, and hold() sets `held`.
    let waits = [Marker::new(lane0.id(), LaneId(0), 2)];
    let cx = StageCx::new(StageId(5), Some(LaneId(0)), &waits, &lanes, &source, &held).unwrap();
    assert_eq!(cx.lane_handle().unwrap().id(), lane0.id());
    assert_eq!(cx.waits, &waits);
    let run_gate = cx.hold();
    assert!(held.load(Ordering::Relaxed));
    assert_eq!(source.hold_gate_in_run_calls.load(Ordering::SeqCst), 1);
    run_gate.release();
    assert_eq!(target.releases.load(Ordering::SeqCst), 1);
    assert_eq!(target.last_release_stage.load(Ordering::SeqCst), 5);

    // GateRef::new sets `taken` on hold() and delivers failures to GateTarget.
    let taken = Cell::new(false);
    let gate_ref = GateRef::new(&source, StageId(6), &taken);
    let gate = gate_ref.hold();
    assert!(taken.get());
    assert_eq!(source.hold_gate_calls.load(Ordering::SeqCst), 1);
    gate.fail(StageError::Corrupt("bad input".into()));
    assert_eq!(target.fails.load(Ordering::SeqCst), 1);
    assert_eq!(target.last_fail_stage.load(Ordering::SeqCst), 6);
    assert!(target.last_fail_corrupt.load(Ordering::SeqCst));

    // Failing a gate with non-failure variants (e.g. Held) or dropping it reports Fatal.
    Gate::from_target(target.clone(), StageId(7)).fail(StageError::Held);
    assert_eq!(target.fails.load(Ordering::SeqCst), 2);
    assert_eq!(target.last_fail_stage.load(Ordering::SeqCst), 7);
    assert!(target.last_fail_fatal.load(Ordering::SeqCst));

    target.last_fail_fatal.store(false, Ordering::SeqCst);
    drop(Gate::from_target(target.clone(), StageId(8)));
    assert_eq!(target.fails.load(Ordering::SeqCst), 3);
    assert_eq!(target.last_fail_stage.load(Ordering::SeqCst), 8);
    assert!(target.last_fail_fatal.load(Ordering::SeqCst));
}

#[test]
fn work_source_close_contains_stranded_panic_and_delivers_alive_frame_to_dead_letters() {
    let sink = Arc::new(QueueIngestSink::new());
    sink.delegate().add_downstream(Arc::new(NoopReceiver));
    let dead_lettered = Arc::new(AtomicUsize::new(0));
    let handle = {
        let dead_lettered = dead_lettered.clone();
        DeadLetterHandle::new(sink.clone(), move |frame, reason| {
            assert_eq!(reason, DeadLetterReason::SourceDropped);
            assert_eq!(frame.downcast_ref::<WaitFrame>().unwrap().id, 55);
            dead_lettered.fetch_add(1, Ordering::SeqCst);
        })
    };

    let source =
        WorkSource::new(WorkSourceSpec::new(0, Clock::wall()).with_dead_letters(handle)).unwrap();
    let stranded_count = Arc::new(AtomicUsize::new(0));
    source
        .offer(TypedFrame::new(
            FrameHeader::new(55),
            WaitFrame {
                id: 55,
                wait: None,
                ready: Arc::new(AtomicBool::new(true)),
                ready_at: None,
                stranded_panic: true,
                stranded_count: Some(stranded_count.clone()),
                dropped_count: None,
            },
        ))
        .unwrap();

    // Closing the source catches the panic in Deferrable::stranded and still hands the alive
    // frame to dead_letters via euhedral_core::ingest::give_up.
    source.close();
    assert_eq!(stranded_count.load(Ordering::SeqCst), 1);

    let mut wrappers = Vec::new();
    sink.delegate()
        .pull(&mut |frame| wrappers.push(frame), &mut |_| false, u64::MAX);
    let executor = DefaultExecutor::new();
    for wrapper in wrappers {
        executor.run(wrapper);
    }
    assert_eq!(dead_lettered.load(Ordering::SeqCst), 1);
}

#[cfg(feature = "testing")]
#[test]
fn testing_stage_module_is_public() {
    use euhedral_graph::testing::FakeTimeline;
    use euhedral_graph::testing::stage::{GateEvent, HarnessRun, PassGate, StageHarness};

    struct SimpleStage;
    impl Stage<u64> for SimpleStage {
        fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    let (lanes, _timelines) = FakeTimeline::pool(&["lane0"]);
    let harness = StageHarness::new(lanes).on_lane(LaneId(0)).unwrap();
    let run: HarnessRun = harness.run(&SimpleStage, &1);
    assert!(run.result.is_ok());
    let pass: PassGate = harness.pass_gate(&SimpleStage, &1);
    assert!(pass.open);
    let events: Vec<GateEvent> = harness.gate_events();
    assert!(events.is_empty());
}

#[test]
fn stage_graph_start_with_kill_switch_cancels_single_quantum_and_preserves_refusal_contract() {
    struct CountingStage {
        runs: Arc<AtomicUsize>,
        abandoned: Arc<AtomicUsize>,
    }

    impl Stage<u64> for CountingStage {
        fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            Ok(Submitted::done())
        }

        fn abandoned(&self, _quantum: &u64, _home: Option<&dyn Timeline>) {
            self.abandoned.fetch_add(1, Ordering::Relaxed);
        }
    }

    let lanes = Arc::new(LanePool::new(vec![StubLane::new() as Arc<dyn Timeline>]).unwrap());
    let runtime = GraphRuntime {
        lanes,
        clock: Clock::wall(),
        retries: Arc::default(),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    };

    let mut spec = StageGraphSpec::new();
    let s0 = spec.stage(StageSpec {
        name: "first",
        lanes: Vec::new(),
    });
    let s1 = spec.stage(StageSpec {
        name: "second",
        lanes: Vec::new(),
    });
    spec.edge(s0, s1, EdgeKind::Submission).unwrap();

    let s0_runs = Arc::new(AtomicUsize::new(0));
    let s1_runs = Arc::new(AtomicUsize::new(0));
    let s0_abandoned = Arc::new(AtomicUsize::new(0));
    let s1_abandoned = Arc::new(AtomicUsize::new(0));
    let completed = Arc::new(AtomicUsize::new(0));
    let killed = Arc::new(AtomicUsize::new(0));
    let completed_cb = completed.clone();
    let killed_cb = killed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(CountingStage {
                runs: s0_runs.clone(),
                abandoned: s0_abandoned.clone(),
            }) as Arc<dyn Stage<u64>>,
            Arc::new(CountingStage {
                runs: s1_runs.clone(),
                abandoned: s1_abandoned.clone(),
            }),
        ],
        runtime,
        move |_q: u64, outcome: QuantumOutcome| match outcome {
            QuantumOutcome::Completed => {
                completed_cb.fetch_add(1, Ordering::Relaxed);
            }
            QuantumOutcome::Killed => {
                killed_cb.fetch_add(1, Ordering::Relaxed);
            }
            other => panic!("unexpected quantum outcome: {other:?}"),
        },
    )
    .unwrap();
    let source = graph.source().unwrap();
    let executor = DefaultExecutor::new();
    let pump = || {
        loop {
            let mut frames = Vec::new();
            source.pull(&mut |f| frames.push(f), &mut |_| false, u64::MAX);
            if frames.is_empty() {
                break;
            }
            for frame in frames {
                executor.run(frame);
            }
        }
    };

    // Start q1 with a per-run kill switch and q2 without one; kill q1 after its first stage.
    let sw1 = Arc::new(AtomicBool::new(false));
    let q1_ref = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), sw1.clone())
        .unwrap();
    let q2_ref = graph.start(2, Vec::new(), Some(0)).unwrap();

    // Unknown stage refusal leaves quantum and kill_switch untouched.
    let bad_switch = Arc::new(AtomicBool::new(false));
    let err = graph
        .start_with_kill_switch(
            99,
            [ExternalEdge {
                from: q1_ref.clone(),
                from_stage: StageId(0),
                to_stage: StageId(42),
                kind: EdgeKind::Submission,
            }],
            Some(0),
            bad_switch.clone(),
        )
        .unwrap_err();
    assert_eq!(err.quantum, 99);
    assert_eq!(err.error, GraphError::UnknownStage(StageId(42)));
    assert!(!bad_switch.load(Ordering::Acquire));

    drop(q1_ref);
    drop(q2_ref);

    // Run one frame (q1 stage 0), then flip sw1 so only q1 is canceled.
    let mut one = Vec::new();
    source.pull(&mut |f| one.push(f), &mut |_| false, 1);
    assert_eq!(one.len(), 1);
    executor.run(one.pop().unwrap());
    sw1.store(true, Ordering::Release);

    pump();
    assert_eq!(s0_runs.load(Ordering::Relaxed), 2);
    assert_eq!(s1_runs.load(Ordering::Relaxed), 1);
    assert_eq!(s0_abandoned.load(Ordering::Relaxed), 0);
    assert_eq!(s1_abandoned.load(Ordering::Relaxed), 1);
    assert_eq!(completed.load(Ordering::Relaxed), 1);
    assert_eq!(killed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
    assert!(!graph.is_complete());

    // Graph-wide kill_all_and_complete kills a start_with_kill_switch quantum without mutating its
    // switch, then refuses new starts with GraphError::Closed.
    let sw3 = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(3, Vec::new(), Some(0), sw3.clone())
        .unwrap();
    graph.kill_all_and_complete();
    pump();
    assert!(!sw3.load(Ordering::Acquire));
    assert_eq!(killed.load(Ordering::Relaxed), 2);
    assert_eq!(graph.live(), 0);
    assert!(graph.is_complete());

    let closed_switch = Arc::new(AtomicBool::new(false));
    let closed = graph
        .start_with_kill_switch(4, Vec::new(), Some(0), closed_switch.clone())
        .unwrap_err();
    assert_eq!(closed.quantum, 4);
    assert_eq!(closed.error, GraphError::Closed);
    assert!(!closed_switch.load(Ordering::Acquire));
}

#[test]
fn once_frame_implements_deferrable_and_cancels_on_stranded() {
    fn _assert_deferrable<T: Deferrable>() {}
    _assert_deferrable::<OnceFrame<fn(bool)>>();

    let ran = Arc::new(AtomicUsize::new(0));
    let cancelled = Arc::new(AtomicUsize::new(0));
    let ran_cb = Arc::clone(&ran);
    let cancelled_cb = Arc::clone(&cancelled);
    let mut frame = OnceFrame::new(1, move |did_run| {
        if did_run {
            ran_cb.fetch_add(1, Ordering::Relaxed);
        } else {
            cancelled_cb.fetch_add(1, Ordering::Relaxed);
        }
    });

    assert_eq!(frame.wait(), None);
    assert!(frame.is_ready(Instant::now()));

    frame.stranded();
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    assert_eq!(cancelled.load(Ordering::Relaxed), 1);

    frame.stranded();
    drop(frame);
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    assert_eq!(cancelled.load(Ordering::Relaxed), 1);
}
