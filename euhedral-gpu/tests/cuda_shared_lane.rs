//! Shared lanes on a real device: many workers submit to one lane through `&self`, the stages of a graph submit to their
//! lanes through their context, and retirement is read and settled in a frame. Every test skips, passing, when no
//! driver or device is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures: peer threads stand in for the lattice's workers, Mutexes hold the outcome log they fill, the markers a lane gave and what a quantum holds, and the test sleeps between looks"
)]

mod common;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use common::cuda_support::{Pinned, device_word, gpu, module, wait_until};
use common::lock;
use euhedral_core::frames::Failure;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_gpu::cuda::{CudaKernel, CudaQueue};
use euhedral_gpu::{
    Args, Gpu, GpuError, GraphHold, Lane, LaneEnqueue, LaneStream, Launch, Module, SharedLanes,
    Stream, StreamOptions, open_shared_lanes,
};
use euhedral_graph::{
    Clock, ControlError, DEFAULT_RETRY_BACKSTOP, EdgeKind, GraphRuntime, LaneControl, LaneId,
    LanePool, Marker, QuantumOutcome, QueueId, RetireSlot, Stage, StageCx, StageError, StageGraph,
    StageGraphSpec, StageSpec, Submitted, Timeline,
};

fn lanes(gpu: &Arc<euhedral_gpu::cuda::CudaGpu>, count: usize) -> SharedLanes<CudaQueue> {
    let names = ["a", "b", "c", "d"];
    let specs: Vec<(&str, StreamOptions)> = names[..count]
        .iter()
        .map(|name| (*name, StreamOptions::default()))
        .collect();
    open_shared_lanes(gpu, &specs).unwrap()
}

#[test]
fn owned_stream_handles_only_query_while_shared_lanes_submit() {
    let Some(gpu) = gpu() else { return };
    let (_, mut streams) = gpu
        .open_lanes(&["owned"], StreamOptions::default())
        .unwrap();
    let mut stream = streams.pop().unwrap();
    let query = stream.shared();
    assert!(query.control().is_none());
    assert!(stream.queue().control().is_none());
    let marker = stream.mark().unwrap();
    let slot = Arc::new(RetireSlot::new());
    let mut hold = GraphHold::default();
    assert_eq!(query.issued(), marker.value);
    assert!(matches!(
        query.submit(|_| panic!("owned query ran submission")),
        Err::<(), _>(GpuError::Invalid(_))
    ));
    assert!(matches!(
        query.submit_held(&mut hold, |_| panic!("owned query ran held submission")),
        Err::<(), _>(GpuError::Invalid(_))
    ));
    assert!(matches!(
        query.submit_marked_after(&[], |_| panic!("owned query ran marked submission")),
        Err::<((), _), _>(GpuError::Invalid(_))
    ));
    assert!(matches!(query.mark(), Err(GpuError::Invalid(_))));
    assert!(matches!(
        query.await_marker(marker),
        Err(ControlError::Invalid(_))
    ));
    assert!(matches!(
        query.notify_retired(&slot),
        Err(ControlError::Invalid(_))
    ));
    assert!(matches!(
        gpu.record_on(&[&query], &mut hold, |_| panic!("owned query ran capture")),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        query.confirm_retired(700),
        Some(ControlError::Invalid(_))
    ));
    assert!(gpu.poisoned().is_none());
    #[cfg(feature = "test-hooks")]
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| query.raw_stream_for_tests()))
            .is_err()
    );

    drop(stream);
    assert!(query.control().is_none());
    assert!(matches!(
        query.confirm_retired(700),
        Some(ControlError::Invalid(_))
    ));
    assert!(gpu.poisoned().is_none());
    assert_eq!(query.completed(), marker.value);

    let shared = lanes(&gpu, 1);
    let lane = shared.pool.lane(LaneId(0)).unwrap();
    assert!(lane.control().is_some());
    assert_eq!(lane.mark().unwrap().value, 1);
}

/// Sixteen workers submit increments and marks to one lane at once. Every marker is distinct, the numbers are
/// contiguous, each worker's own markers rise, the device completes them all, and every increment ran.
#[test]
fn many_workers_submit_to_one_lane_and_every_marker_completes_in_order() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let add = module.kernel("add_u32").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    const WORKERS: usize = 16;
    const EACH: usize = 200;
    let markers = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                let mut mine = Vec::with_capacity(EACH);
                for _ in 0..EACH {
                    // A refusal comes before any work: the launch is entered once per marker made.
                    let marker = loop {
                        let made = lane.submit_marked(|q| {
                            // SAFETY: the device word is live and 256 bytes; the kernel adds 1 to its first element.
                            unsafe {
                                q.launch(
                                    &add,
                                    Launch::linear(1, 1),
                                    &Args::new()
                                        .device(block.addr)
                                        .device(block.addr)
                                        .arg(1u32)
                                        .arg(1u32),
                                )
                            }
                        });
                        match made {
                            Ok(((), marker)) => break marker,
                            Err(GpuError::Busy) => std::thread::yield_now(),
                            Err(other) => panic!("{other}"),
                        }
                    };
                    mine.push(marker.value);
                }
                assert!(
                    mine.windows(2).all(|w| w[0] < w[1]),
                    "a worker's own markers rise"
                );
                lock(&markers).extend(mine);
            });
        }
    });
    let mut values = std::mem::take(&mut *lock(&markers));
    values.sort_unstable();
    assert_eq!(
        values,
        (1..=(WORKERS * EACH) as u64).collect::<Vec<_>>(),
        "distinct and contiguous"
    );
    assert!(
        wait_until(Duration::from_secs(20), || TimelineExt::done(&*lane)
            >= (WORKERS * EACH) as u64),
        "the device completes every marker"
    );
    // Read the word back on the same lane, behind everything.
    let host = pinned.word();
    lane.submit(|q| {
        // SAFETY: the pinned word is 4 bytes and lives until the lanes are gone; the device word is live.
        unsafe { q.copy_to_host(host.bytes(), block.addr, 4) }
    })
    .unwrap();
    let last = loop {
        match lane.mark() {
            Ok(marker) => break marker,
            Err(GpuError::Busy) => std::thread::yield_now(),
            Err(other) => panic!("{other}"),
        }
    };
    assert!(wait_until(Duration::from_secs(20), || lanes
        .queues
        .reached(last)));
    assert_eq!(host.load(), (WORKERS * EACH) as u32, "every launch ran");
}

/// `completed()` of a lane, by its trait.
trait TimelineExt {
    fn done(&self) -> u64;
}

impl TimelineExt for CudaQueue {
    fn done(&self) -> u64 {
        euhedral_graph::Timeline::completed(self)
    }
}

/// The receiver of the graph's source: the frames a `request` delivers wait in its queue for the workers.
struct Collect(Producer<FrameBox, Multi>);

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        assert!(self.0.offer(frame).is_ok(), "the delivery queue has room");
    }

    fn on_complete(&self) {}

    fn on_error(&self, _: Failure) {}
}

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

#[derive(Debug)]
struct ObservedLane {
    queue: Arc<CudaQueue>,
    visible: AtomicBool,
    refused_waits: AtomicUsize,
}

impl Timeline for ObservedLane {
    fn id(&self) -> QueueId {
        self.queue.id()
    }

    fn name(&self) -> &str {
        self.queue.name()
    }

    fn completed(&self) -> u64 {
        if self.visible.load(Ordering::Acquire) {
            self.queue.completed()
        } else {
            0
        }
    }

    fn issued(&self) -> u64 {
        self.queue.issued()
    }

    fn control(&self) -> Option<&dyn LaneControl> {
        self.queue.control().map(|_| self as &dyn LaneControl)
    }
}

impl LaneControl for ObservedLane {
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
        let result = self.queue.await_marker(marker);
        if matches!(result, Err(ControlError::Invalid(_))) {
            self.refused_waits.fetch_add(1, Ordering::Relaxed);
        }
        result
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        self.queue.notify_retired(slot)
    }

    fn confirm_retired(&self, status: i32) -> Option<ControlError> {
        self.queue.confirm_retired(status)
    }
}

struct PreSubmitted(Marker);

impl Stage<(), ObservedLane> for PreSubmitted {
    fn run(&self, _: &(), _: &StageCx<'_, ObservedLane>) -> Result<Submitted, StageError> {
        Ok(Submitted::marker(self.0))
    }
}

#[test]
fn query_home_uses_shared_retirement_then_falls_back_on_foreign_marker() {
    let Some(gpu) = gpu() else { return };
    let options = [StreamOptions::default()];
    let mut owned = gpu
        .open_lanes_at(LaneId(0), &["owned"], &options)
        .unwrap()
        .pop()
        .unwrap();
    let shared = gpu
        .open_shared_lanes_at(LaneId(1), &["shared"], &options)
        .unwrap()
        .pop()
        .unwrap();
    let owned_marker = owned.mark().unwrap();
    let shared_marker = shared.mark().unwrap();
    let home = Arc::new(ObservedLane {
        queue: owned.shared(),
        visible: AtomicBool::new(false),
        refused_waits: AtomicUsize::new(0),
    });
    let other = Arc::new(ObservedLane {
        queue: shared,
        visible: AtomicBool::new(true),
        refused_waits: AtomicUsize::new(0),
    });
    let lanes = Arc::new(LanePool::typed(vec![home.clone(), other.clone()]).unwrap());

    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "owned",
        lanes: vec![LaneId(0)],
    });
    spec.stage(StageSpec {
        name: "shared",
        lanes: vec![LaneId(1)],
    });
    let completed = Arc::new(AtomicBool::new(false));
    let observed = completed.clone();
    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(PreSubmitted(owned_marker)),
            Arc::new(PreSubmitted(shared_marker)),
        ],
        GraphRuntime {
            lanes,
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |(), outcome| {
            assert!(matches!(outcome, QuantumOutcome::Completed));
            observed.store(true, Ordering::Release);
        },
    )
    .unwrap();
    let (_, tx, rx) = MpmcQueue::<FrameBox>::bounded_with_handles(64);
    let source = graph.source().unwrap();
    source.clone().add_downstream(Arc::new(Collect(tx)));
    let _ = graph.start((), None::<euhedral_graph::ExternalEdge>, Some(0));
    let inside = ClaimCell::new(());
    let step = || {
        if let Some(frame) = rx
            .poll()
            .or_else(|| common::refill_alone(&*source, &inside))
        {
            run_frame(frame);
        }
    };

    assert!(
        wait_until(Duration::from_secs(5), || {
            step();
            other.refused_waits.load(Ordering::Relaxed) != 0
        }),
        "the shared lane did not refuse the foreign marker"
    );
    assert!(!completed.load(Ordering::Acquire));

    home.visible.store(true, Ordering::Release);
    assert!(
        wait_until(Duration::from_secs(5), || {
            step();
            completed.load(Ordering::Acquire)
        }),
        "the graph did not finish after both lane markers became visible"
    );
}

/// What a quantum works on: a device word, and the host word its last stage copies it to.
struct Work {
    word: u64,
    host: common::HostWord,
}

/// Stage one: sets the word to 3. Stage two, on another lane: doubles it and copies it to the host. In the wrong order
/// the host sees 12 (doubled before it was set, the first time 0, then the last quantum's 6).
struct Steps {
    kernel: CudaKernel,
    /// Burns about a millisecond on the device, so that a second stage that did not wait would overtake the first.
    spin: CudaKernel,
    last: bool,
}

impl Stage<Work, CudaQueue> for Steps {
    fn run(&self, work: &Work, cx: &StageCx<'_, CudaQueue>) -> Result<Submitted, StageError> {
        let lane = cx.lane_handle().expect("a stage with a lane");
        for marker in cx.waits {
            lane.await_marker(*marker)
                .map_err(|e| StageError::Corrupt(e.to_string()))?;
        }
        let (a, b) = if self.last {
            (2.0f32, 0.0f32)
        } else {
            (0.0, 3.0)
        };
        let made = lane.submit_marked(|q| {
            // SAFETY: the device word is live; the kernel reads and writes its first float. The host word is pinned and
            // outlives the quantum.
            unsafe {
                if !self.last {
                    q.launch(
                        &self.spin,
                        Launch::linear(1, 1),
                        &Args::new().arg(2_000_000u64),
                    )?;
                }
                q.launch(
                    &self.kernel,
                    Launch::linear(1, 1),
                    &Args::new()
                        .device(work.word)
                        .device(work.word)
                        .arg(a)
                        .arg(b)
                        .arg(1u32),
                )?;
                if self.last {
                    q.copy_to_host(work.host.bytes(), work.word, 4)?;
                }
                Ok(())
            }
        });
        match made {
            Ok(((), marker)) => Ok(Submitted::marker(marker)),
            Err(GpuError::Busy) => Err(StageError::Retry),
            Err(e) => Err(StageError::Corrupt(e.to_string())),
        }
    }
}

/// Four workers run quanta of a two-stage graph, each stage on its own lane, at once: the second stage awaits the first's
/// marker on the device (the host reads 6, not 12), and a quantum retires only when both lanes reached their markers.
#[test]
fn stages_submit_on_their_lanes_and_the_boundary_covers_both() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let axpb = module.kernel("axpb").unwrap();
    let spin = module.kernel("spin").unwrap();
    let lanes = lanes(&gpu, 2);
    let (_, queue_producer, queue_consumer) = MpmcQueue::<FrameBox>::bounded_with_handles(1024);
    let frames: Consumer<FrameBox, Multi> = queue_consumer;
    let mut spec = StageGraphSpec::new();
    let first = spec.stage(StageSpec {
        name: "set",
        lanes: vec![LaneId(0)],
    });
    let second = spec.stage(StageSpec {
        name: "double",
        lanes: vec![LaneId(1)],
    });
    spec.edge(first, second, EdgeKind::Submission).unwrap();
    const QUANTA: usize = 64;
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let log = outcomes.clone();
    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(Steps {
                kernel: axpb.clone(),
                spin: spin.clone(),
                last: false,
            }) as Arc<dyn Stage<Work, CudaQueue>>,
            Arc::new(Steps {
                kernel: axpb,
                spin,
                last: true,
            }),
        ],
        GraphRuntime {
            lanes: lanes.pool.clone(),
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |_work, outcome| lock(&log).push(outcome),
    )
    .unwrap();
    let source = graph.source().expect("an unattached graph has a source");
    source
        .clone()
        .add_downstream(Arc::new(Collect(queue_producer)));
    let inside = Arc::new(ClaimCell::new(()));
    let done = Arc::new(AtomicBool::new(false));
    let workers: Vec<_> = (0..4)
        .map(|_| {
            let (frames, source, inside, done) =
                (frames.clone(), source.clone(), inside.clone(), done.clone());
            std::thread::spawn(move || {
                while !done.load(Ordering::Acquire) {
                    if let Some(frame) = frames.poll() {
                        run_frame(frame);
                        continue;
                    }
                    match common::refill_alone(&*source, &inside) {
                        Some(frame) => run_frame(frame),
                        None => std::thread::yield_now(),
                    }
                }
            })
        })
        .collect();
    // Each quantum has its own device word and host word, so the quanta overlap on the device.
    for i in 0..QUANTA {
        // SAFETY: word `i` of the pinned block is 4 bytes, aligned, and outlives the quanta.
        let host =
            unsafe { common::HostWord::from_raw((pinned.word().bytes() as *mut u32).add(i)) };
        let work = Work {
            word: block.addr + 4 * i as u64,
            host,
        };
        let _ = graph.start(work, None::<euhedral_graph::ExternalEdge>, Some(0));
    }
    assert!(
        wait_until(Duration::from_secs(60), || lock(&outcomes).len() == QUANTA),
        "every quantum retired"
    );
    done.store(true, Ordering::Release);
    for worker in workers {
        worker.join().unwrap();
    }
    assert!(
        lock(&outcomes)
            .iter()
            .all(|o| *o == QuantumOutcome::Completed)
    );
    for i in 0..QUANTA {
        // SAFETY: as above; the retirement covered the copy.
        let seen = unsafe { ((pinned.word().bytes() as *const u32).add(i)).read_volatile() };
        assert_eq!(
            f32::from_bits(seen),
            6.0,
            "quantum {i}: the second stage ran after the first"
        );
    }
    assert_eq!(graph.live(), 0);
}

/// Sixteen threads arm a retirement each on one lane while others keep submitting: every party reads the status of its
/// own retirement (a slot it named), none waits for another's, and all arrive.
#[test]
fn parties_arming_retirements_on_one_lane_each_get_their_own() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let spin = module.kernel("spin").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    const PARTIES: usize = 16;
    const EACH: usize = 50;
    let slots: Vec<Arc<RetireSlot>> = (0..PARTIES * EACH)
        .map(|_| Arc::new(RetireSlot::new()))
        .collect();
    std::thread::scope(|scope| {
        for party in 0..PARTIES {
            let (lane, slots, spin) = (&lane, &slots, &spin);
            scope.spawn(move || {
                for round in 0..EACH {
                    lane.submit(|q| {
                        // SAFETY: the kernel only spins.
                        unsafe { q.launch(spin, Launch::linear(1, 1), &Args::new().arg(1_000u64)) }
                    })
                    .unwrap();
                    lane.notify_retired(&slots[party * EACH + round]).unwrap();
                }
            });
        }
    });
    assert!(
        wait_until(Duration::from_secs(30), || slots
            .iter()
            .all(|c| c.status().is_some())),
        "every retirement arrived"
    );
    assert!(slots.iter().all(|c| c.status() == Some(0)));
    assert_eq!(lane.confirm_retired(0).map(|e| e.to_string()), None);
}

struct Counted(Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// A frame settles a retirement: the continuation of a slot is a frame, emitted when the driver's callback filled it.
#[test]
fn a_retirement_slot_is_settled_in_a_frame_after_the_work_before_it() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let spin = module.kernel("spin").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    lane.submit(|q| {
        // SAFETY: the kernel only spins.
        unsafe { q.launch(&spin, Launch::linear(1, 1), &Args::new().arg(1_000_000u64)) }
    })
    .unwrap();
    let slot = Arc::new(RetireSlot::new());
    lane.notify_retired(&slot).unwrap();
    assert!(wait_until(Duration::from_secs(20), || slot
        .status()
        .is_some()));
    assert_eq!(slot.status(), Some(0));
    assert_eq!(lane.confirm_retired(0).map(|e| e.to_string()), None);
}

/// A stage holds a value for its work and releases it in its `retired` hook, which runs once the quantum's device work
/// ended: every quantum's hold is released, each once, with four workers running the frames.
#[test]
fn what_stages_hold_is_released_by_their_hooks_once_per_quantum() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let spin = module.kernel("spin").unwrap();
    let lanes = lanes(&gpu, 2);
    let (_, queue_producer, queue_consumer) = MpmcQueue::<FrameBox>::bounded_with_handles(1024);
    let frames: Consumer<FrameBox, Multi> = queue_consumer;
    let mut spec = StageGraphSpec::new();
    let first = spec.stage(StageSpec {
        name: "one",
        lanes: vec![LaneId(0)],
    });
    let second = spec.stage(StageSpec {
        name: "two",
        lanes: vec![LaneId(1)],
    });
    spec.edge(first, second, EdgeKind::Submission).unwrap();
    struct Holder {
        spin: CudaKernel,
        dropped: Arc<AtomicUsize>,
    }
    struct Held(Mutex<Vec<Counted>>);
    impl Stage<Held, CudaQueue> for Holder {
        fn run(&self, held: &Held, cx: &StageCx<'_, CudaQueue>) -> Result<Submitted, StageError> {
            let lane = cx.lane_handle().expect("a stage with a lane");
            for marker in cx.waits {
                lane.await_marker(*marker)
                    .map_err(|e| StageError::Corrupt(e.to_string()))?;
            }
            let made = lane.submit_marked(|q| {
                // SAFETY: the kernel only spins.
                unsafe {
                    q.launch(
                        &self.spin,
                        Launch::linear(1, 1),
                        &Args::new().arg(10_000u64),
                    )
                }
            });
            match made {
                Ok(((), marker)) => {
                    lock(&held.0).push(Counted(self.dropped.clone()));
                    Ok(Submitted::marker(marker))
                }
                Err(GpuError::Busy) => Err(StageError::Retry),
                Err(e) => Err(StageError::Corrupt(e.to_string())),
            }
        }

        fn retired(&self, held: &Held, committed: bool) {
            assert!(committed);
            lock(&held.0).clear();
        }
    }
    const QUANTA: usize = 64;
    let dropped = Arc::new(AtomicUsize::new(0));
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let log = outcomes.clone();
    let stages: Vec<Arc<dyn Stage<Held, CudaQueue>>> = (0..2)
        .map(|_| {
            Arc::new(Holder {
                spin: spin.clone(),
                dropped: dropped.clone(),
            }) as Arc<dyn Stage<Held, CudaQueue>>
        })
        .collect();
    let graph = StageGraph::new_unattached(
        spec,
        stages,
        GraphRuntime {
            lanes: lanes.pool.clone(),
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |_held, outcome| lock(&log).push(outcome),
    )
    .unwrap();
    let source = graph.source().expect("an unattached graph has a source");
    source
        .clone()
        .add_downstream(Arc::new(Collect(queue_producer)));
    let inside = Arc::new(ClaimCell::new(()));
    let done = Arc::new(AtomicBool::new(false));
    let workers: Vec<_> = (0..4)
        .map(|_| {
            let (frames, source, inside, done) =
                (frames.clone(), source.clone(), inside.clone(), done.clone());
            std::thread::spawn(move || {
                while !done.load(Ordering::Acquire) {
                    if let Some(frame) = frames.poll() {
                        run_frame(frame);
                        continue;
                    }
                    match common::refill_alone(&*source, &inside) {
                        Some(frame) => run_frame(frame),
                        None => std::thread::yield_now(),
                    }
                }
            })
        })
        .collect();
    for _ in 0..QUANTA {
        let _ = graph.start(
            Held(Mutex::default()),
            None::<euhedral_graph::ExternalEdge>,
            Some(0),
        );
    }
    assert!(
        wait_until(Duration::from_secs(60), || lock(&outcomes).len() == QUANTA),
        "every quantum retired"
    );
    done.store(true, Ordering::Release);
    for worker in workers {
        worker.join().unwrap();
    }
    assert!(
        lock(&outcomes)
            .iter()
            .all(|o| *o == QuantumOutcome::Completed)
    );
    assert_eq!(
        dropped.load(Ordering::SeqCst),
        2 * QUANTA,
        "each hold released, once"
    );
    assert_eq!(graph.live(), 0);
}

/// Java `GpuStream.submit(Runnable)`: a library call that enqueues on a stream of its own accord (here the driver\'s memset,
/// standing for a library that enqueues on a stream) runs on the lane's driver stream inside the closure, ordered with the
/// closure\'s other operations and covered by the marker the call claimed before the closure.
#[test]
fn a_library_call_enqueues_on_the_lanes_raw_stream_inside_the_marked_submission() {
    let Some(gpu) = gpu() else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let memset = gpu.device().driver.fns.memset_d8_async;
    let host = pinned.word();
    let ((), marker) = lane
        .submit_marked(|q| {
            // SAFETY: the raw stream is used inside this closure on this thread; the device word is live and 256 bytes;
            // the memset completes on its own.
            let code = unsafe { memset(block.addr, 0x2a, 4, q.raw_stream().unwrap().as_raw()) };
            assert_eq!(code, 0, "the library call was accepted");
            // The closure\'s own operations follow it on the same stream.
            // SAFETY: the pinned word and the device word are live.
            unsafe { q.copy_to_host(host.bytes(), block.addr, 4) }
        })
        .unwrap();
    assert!(wait_until(Duration::from_secs(10), || lanes
        .queues
        .reached(marker)));
    assert_eq!(
        host.load(),
        0x2a2a_2a2a,
        "the copy that follows the library call read what it wrote: one stream, in order"
    );
}

/// Requesting `raw_stream` acquires exclusive SubmitGate access on the lane for the remainder of
/// the closure and lends the lane's stream directly, keeping operations before, during, and after
/// the library call ordered on the lane.
#[test]
fn the_stream_lent_to_a_library_orders_work_on_the_lane() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let spin = module.kernel("spin").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let memset = gpu.device().driver.fns.memset_d8_async;
    let host = pinned.word();
    let ((), marker) = lane
        .submit_marked(|q| {
            // Work the closure enqueued before it asked for the stream: the library's work follows it.
            // SAFETY: the kernel only spins.
            unsafe { q.launch(&spin, Launch::linear(1, 1), &Args::new().arg(1_000_000u64))? };
            let raw = q.raw_stream().expect("a lane lends its stream exclusively");
            assert_eq!(
                raw.as_raw(),
                lane.raw_stream_for_tests(),
                "a shared lane lends its own stream under exclusive SubmitGate access"
            );
            // SAFETY: used inside the closure on this thread; the device word is live; the memset completes on its own.
            let code = unsafe { memset(block.addr, 0x5a, 4, raw.as_raw()) };
            assert_eq!(code, 0);
            Ok(())
        })
        .unwrap();
    // A later submission on the lane follows the library work.
    let ((), copied) = lane
        .submit_marked(|q| {
            // SAFETY: the pinned word and the device word are live.
            unsafe { q.copy_to_host(host.bytes(), block.addr, 4) }
        })
        .unwrap();
    assert!(wait_until(Duration::from_secs(10), || lanes
        .queues
        .reached(copied)));
    assert!(lanes.queues.reached(marker));
    assert_eq!(host.load(), 0x5a5a_5a5a);
}

/// `submit_marked_after` claims the marker before enqueuing waits, orders work behind cross-lane markers on the
/// device, and rejects foreign-pool markers without consuming a slot or running `f`.
#[test]
fn submit_marked_after_orders_cross_lane_work_and_refuses_foreign_wait() {
    let Some(gpu) = gpu() else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let host = pinned.word();
    let lanes_a = lanes(&gpu, 2);
    let lanes_b = lanes(&gpu, 1);
    let lane0 = lanes_a.pool.lane(LaneId(0)).unwrap().clone();
    let lane1 = lanes_a.pool.lane(LaneId(1)).unwrap().clone();
    let foreign = lanes_b.pool.lane(LaneId(0)).unwrap().clone();

    let ((), written) = lane0
        .submit_marked(|q| {
            // SAFETY: the device word is live for the test.
            unsafe { q.memset(block.addr, 0x3c, 4) }
        })
        .unwrap();
    let ((), foreign_m) = foreign.submit_marked(|_| Ok(())).unwrap();

    // A foreign-pool marker is refused up front without running the closure.
    let ran = AtomicUsize::new(0);
    let refused = lane1.submit_marked_after(&[written, foreign_m], |_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    });
    assert!(matches!(refused, Err(GpuError::Invalid(_))), "{refused:?}");
    assert_eq!(ran.load(Ordering::SeqCst), 0);

    // Cross-lane wait orders lane 1's copy behind lane 0's memset.
    let ((), copied) = lane1
        .submit_marked_after(&[written], |q| {
            // SAFETY: the pinned word and device word are live.
            unsafe { q.copy_to_host(host.bytes(), block.addr, 4) }
        })
        .unwrap();
    assert!(wait_until(Duration::from_secs(10), || lanes_a
        .queues
        .reached(copied)));
    assert_eq!(host.load(), 0x3c3c_3c3c);
}

/// Work enqueued by a `submit` or `submit_marked_after` closure before returning `Err` still
/// completes strictly ahead of the next submission on the same `CudaQueue` lane.
#[test]
fn lane_error_after_enqueue_orders_ahead_of_next_submission() {
    let Some(gpu) = gpu() else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned_snap = Pinned::new(&gpu);
    let pinned_mid = Pinned::new(&gpu);
    let pinned_after = Pinned::new(&gpu);
    let pinned_final = Pinned::new(&gpu);
    let host_snap = pinned_snap.word();
    let host_mid = pinned_mid.word();
    let host_after = pinned_after.word();
    let host_final = pinned_final.word();

    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("a", StreamOptions::default()),
            (
                "b",
                StreamOptions {
                    markers: 1,
                    ..StreamOptions::default()
                },
            ),
        ],
    )
    .unwrap();
    let lane_a = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let lane_b = lanes.pool.lane(LaneId(1)).unwrap().clone();

    // Four disjoint 4-byte words inside the 256-byte zeroed device allocation.
    let buf = block.addr;
    let snap = block.addr + 16;
    let mid_snap = block.addr + 32;
    let after_snap = block.addr + 48;

    // Case 1: `Lane::submit` enqueues a memset and returns `Err`; the next submission copies `buf`
    // before overwriting it, proving the failing closure's work ran strictly ahead.
    let failed: Result<(), GpuError> = lane_a.submit(|q| {
        // SAFETY: `buf` is a live 4-byte device word in `block`.
        unsafe { q.memset(buf, 0x11, 4)? };
        Err(GpuError::Invalid("after submit enqueue".into()))
    });
    assert!(matches!(failed, Err(GpuError::Invalid(_))));

    let ((), done_a) = lane_a
        .submit_marked(|q| {
            // SAFETY: `buf`, `snap`, and `host_snap` are disjoint live allocations until `lanes` drops.
            unsafe {
                q.copy_on_device(snap, buf, 4)?;
                q.memset(buf, 0x22, 4)?;
                q.copy_to_host(host_snap.bytes(), snap, 4)
            }
        })
        .unwrap();
    assert!(wait_until(Duration::from_secs(10), || lanes
        .queues
        .reached(done_a)));
    assert_eq!(host_snap.load(), 0x1111_1111);

    // Case 2: `Lane::submit_marked_after` behind a cross-lane wait enqueues device work and returns
    // `Err`; the single marker slot on `lane_b` is released and the next submission observes the
    // work enqueued before `Err`.
    let ((), m_a) = lane_a
        .submit_marked(|q| {
            // SAFETY: `buf` is a live 4-byte device word in `block`.
            unsafe { q.memset(buf, 0xaa, 4) }
        })
        .unwrap();

    let failed_after: Result<((), _), _> = lane_b.submit_marked_after(&[m_a], |q| {
        // SAFETY: `buf` and `mid_snap` are disjoint live 4-byte device words in `block`.
        unsafe {
            q.copy_on_device(mid_snap, buf, 4)?;
            q.memset(buf, 0xbb, 4)?;
        }
        Err(GpuError::Invalid(
            "after submit_marked_after enqueue".into(),
        ))
    });
    assert!(matches!(failed_after, Err(GpuError::Invalid(_))));

    let ((), done_b) = lane_b
        .submit_marked(|q| {
            // SAFETY: device words and pinned host words are disjoint and live until `lanes` drops.
            unsafe {
                q.copy_on_device(after_snap, buf, 4)?;
                q.memset(buf, 0xcc, 4)?;
                q.copy_to_host(host_mid.bytes(), mid_snap, 4)?;
                q.copy_to_host(host_after.bytes(), after_snap, 4)?;
                q.copy_to_host(host_final.bytes(), buf, 4)
            }
        })
        .unwrap();
    assert!(wait_until(Duration::from_secs(10), || lanes
        .queues
        .reached(done_b)));
    assert_eq!(host_mid.load(), 0xaaaa_aaaa);
    assert_eq!(host_after.load(), 0xbbbb_bbbb);
    assert_eq!(host_final.load(), 0xcccc_cccc);
}
