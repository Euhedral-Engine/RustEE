//! Recurring sequences recorded and replayed through shared lanes on a real device: a stage of a stage graph replays a
//! cached graph on its lane, workers that run one key at once each get an instance of their own, and what the work reads
//! is held by the quantum until the stage's hook. Every test skips, passing, when no driver or device is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures: peer threads stand in for the lattice's workers and the test waits for the device"
)]

mod common;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex, PoisonError};
use std::time::Duration;

use common::cuda_support::{Pinned, device_word, gpu, module, wait_until, zero};
use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};
use euhedral_gpu::cuda::{CudaGpu, CudaKernel, CudaQueue};
use euhedral_gpu::{
    Args, Enqueue, Gpu, GpuError, Graph, GraphBody, GraphHold, Lane, LaneEnqueue, LaneStream,
    Launch, Module, Ran, Sequence, SharedGraphCache, SharedLanes, StreamOptions, open_shared_lanes,
};
use euhedral_graph::{
    Clock, Completions, DEFAULT_RETRY_BACKSTOP, EdgeKind, GraphRuntime, LaneId, QuantumOutcome,
    Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageSpec, Submitted,
};
use euhedral_memory::cuda::DeviceMemory;
use euhedral_memory::{Backend, Block, LocationId};

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

const QUANTA: usize = 256;

/// A zeroed device allocation of `bytes`.
fn words(gpu: &Arc<CudaGpu>, bytes: usize) -> (DeviceMemory, Block) {
    let mem = DeviceMemory {
        device: gpu.device().clone(),
        location: LocationId(0),
    };
    let block = mem.alloc(bytes as u64).unwrap();
    zero(gpu, block.addr, bytes);
    (mem, block)
}

fn lanes(gpu: &Arc<CudaGpu>, count: usize) -> SharedLanes<CudaQueue> {
    let names = ["a", "b", "c", "d"];
    let specs: Vec<(&str, StreamOptions)> = names[..count]
        .iter()
        .map(|name| (*name, StreamOptions::default()))
        .collect();
    open_shared_lanes(gpu, &specs).unwrap()
}

struct Counted(Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// Stage one sets the word to 3 (behind a spin, so that a second stage that did not wait would overtake it); stage two
/// doubles it. In the wrong order the word ends at 3, not 6.
/// Cycles stage one burns on the device, so that the lanes back up and quanta overlap.
const SPIN_CYCLES: u64 = 2_000_000;

struct Steps {
    axpb: CudaKernel,
    spin: CudaKernel,
    word: u64,
    /// The word the second stage writes: twice the first's, plus one.
    out: u64,
    last: bool,
    /// Called inside every pass, to hold threads together.
    inside: Option<Arc<Barrier>>,
    keeps: Option<Arc<AtomicUsize>>,
}

impl GraphBody<CudaGpu> for Steps {
    fn enqueue<E: Enqueue<Kernel = CudaKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        if let Some(barrier) = &self.inside {
            barrier.wait();
        }
        // SAFETY: the device words are live; the kernel reads and writes its first float.
        unsafe {
            let axpb = |enq: &mut E, dst: u64, a: f32, b: f32| {
                enq.launch(
                    &self.axpb,
                    Launch::linear(1, 1),
                    &Args::new()
                        .device(dst)
                        .device(self.word)
                        .arg(a)
                        .arg(b)
                        .arg(1u32),
                )
            };
            if self.last {
                // Reads the first stage's word into a second one (2y + 1), then doubles it in place.
                axpb(enq, self.out, 2.0, 1.0)?;
                axpb(enq, self.word, 2.0, 0.0)?;
            } else {
                enq.launch(
                    &self.spin,
                    Launch::linear(1, 1),
                    &Args::new().arg(SPIN_CYCLES),
                )?;
                axpb(enq, self.word, 0.0, 3.0)?;
            }
        }
        if let Some(count) = &self.keeps {
            enq.keep(Box::new(Counted(count.clone())));
        }
        Ok(())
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

/// A frame the graph's source holds, else one of the completions; else a request of the source, which delivers its
/// frame to the receiver's queue.
fn refill(source: &dyn LatticeSource, completions: &Completions) -> Option<FrameBox> {
    let mut frame = None;
    source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
    if frame.is_none() {
        completions.reap();
        completions.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
    }
    if frame.is_none() {
        source.request(1);
    }
    frame
}

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

/// A quantum: the device word its stages work on, and what they hold for their work.
struct Work {
    word: u64,
    out: u64,
    hold: Mutex<GraphHold>,
}

struct Replays {
    cache: Arc<SharedGraphCache<CudaGpu, u32>>,
    gpu: Arc<CudaGpu>,
    axpb: CudaKernel,
    spin: CudaKernel,
    key: u32,
    last: bool,
    keeps: Arc<AtomicUsize>,
    hooks: Arc<AtomicUsize>,
}

impl Stage<Work, CudaQueue> for Replays {
    fn run(&self, work: &Work, cx: &StageCx<'_, CudaQueue>) -> Result<Submitted, StageError> {
        let lane = cx.lane_handle().expect("a stage with a lane");
        let mut body = Steps {
            axpb: self.axpb.clone(),
            spin: self.spin.clone(),
            word: work.word,
            out: work.out,
            last: self.last,
            inside: None,
            keeps: Some(self.keeps.clone()),
        };
        let mut hold = lock(&work.hold);
        let made = lane.submit_marked(|_| {
            self.cache
                .run_after(&self.gpu, lane, cx.waits, self.key, &mut body, &mut hold)
        });
        match made {
            Ok((_, marker)) => Ok(Submitted::marker(marker)),
            Err(GpuError::Busy) => Err(StageError::Retry),
            Err(e) => Err(StageError::Corrupt(e.to_string())),
        }
    }

    fn retired(&self, work: &Work, committed: bool) {
        assert!(committed);
        self.hooks.fetch_add(1, Ordering::SeqCst);
        lock(&work.hold).release();
    }
}

/// Four workers run quanta of a two-stage graph, each stage replaying a cached graph on its own lane, with at most
/// `window` quanta in flight: the second stage awaits the first's marker on the device (the word ends at 6, not 3), a
/// quantum retires only when both lanes reached their markers, and the stages' hooks release what the work read.
///
/// With several workers submitting to one stream, a `cuGraphLaunch` could overtake the `cuStreamWaitEvent` its own thread
/// issued just before it (driver 615.71.09, CUDA 13.4): a replay that launched on the lane lost this ordering in a large
/// share of the runs of a window of 16 or 32 quanta. A replay now forks a private stream from the lane and joins it back.
fn overlapping_quanta(window: usize) {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = words(&gpu, 8 * QUANTA);
    let pinned = Pinned::new(&gpu);
    let (axpb, spin) = (
        module.kernel("axpb").unwrap(),
        module.kernel("spin").unwrap(),
    );
    let lanes = lanes(&gpu, 2);
    let completions = Completions::new(&lanes.queues);
    let queue = MpmcQueue::<FrameBox>::bounded(1024);
    let frames: Consumer<FrameBox, Multi> = queue.consumer();
    let mut spec = StageGraphSpec::new();
    let first = spec.stage(StageSpec {
        name: "set",
        ordered: None,
        lanes: vec![LaneId(0)],
    });
    let second = spec.stage(StageSpec {
        name: "double",
        ordered: None,
        lanes: vec![LaneId(1)],
    });
    spec.edge(first, second, EdgeKind::Submission).unwrap();
    let cache = Arc::new(SharedGraphCache::<CudaGpu, u32>::new());
    let (keeps, hooks) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
    let stage = |key: u32, last: bool| {
        Arc::new(Replays {
            cache: cache.clone(),
            gpu: gpu.clone(),
            axpb: axpb.clone(),
            spin: spin.clone(),
            key,
            last,
            keeps: keeps.clone(),
            hooks: hooks.clone(),
        }) as Arc<dyn Stage<Work, CudaQueue>>
    };
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let log = outcomes.clone();
    let graph = StageGraph::new_unattached(
        spec,
        vec![stage(1, false), stage(2, true)],
        GraphRuntime {
            completions: completions.clone(),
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
        .add_downstream(Arc::new(Collect(queue.producer())));
    let gate = Arc::new(Mutex::new(()));
    let done = Arc::new(AtomicBool::new(false));
    let workers: Vec<_> = (0..4)
        .map(|_| {
            let (frames, completions, source, gate, done) = (
                frames.clone(),
                completions.clone(),
                source.clone(),
                gate.clone(),
                done.clone(),
            );
            std::thread::spawn(move || {
                while !done.load(Ordering::Acquire) {
                    if let Some(frame) = frames.poll() {
                        run_frame(frame);
                        continue;
                    }
                    // One thread at a time is inside the source.
                    let frame = {
                        let _one = lock(&gate);
                        refill(&*source, &completions)
                    };
                    match frame {
                        Some(frame) => run_frame(frame),
                        None => std::thread::yield_now(),
                    }
                }
            })
        })
        .collect();
    let kill = Arc::new(AtomicBool::new(false));
    // Each quantum has its own device word, so the quanta overlap on the device and take their own arguments.
    for i in 0..QUANTA {
        while i >= window && lock(&outcomes).len() + window <= i {
            std::thread::yield_now();
        }
        let work = Work {
            word: block.addr + 8 * i as u64,
            out: block.addr + 8 * i as u64 + 4,
            hold: Mutex::default(),
        };
        let _ = graph.start(work, kill.clone(), None::<euhedral_graph::ExternalEdge>);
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
    assert_eq!(hooks.load(Ordering::SeqCst), 2 * (QUANTA));
    // Read the words back on lane 0, behind everything.
    let lane = lanes.pool.lane(LaneId(0)).clone();
    let host = pinned.word();
    for i in 0..QUANTA {
        let (_, marker) = lane
            .submit_marked(|q| {
                // SAFETY: the pinned block holds the words; the device words are live.
                unsafe { q.copy_to_host(host.bytes().add(8 * i), block.addr + 8 * i as u64, 8) }
            })
            .unwrap();
        assert!(wait_until(Duration::from_secs(10), || lanes
            .queues
            .reached(marker)));
    }
    for i in 0..QUANTA {
        // SAFETY: the copy ended (its marker was reached).
        let (y, z) = unsafe {
            let at = (host.bytes() as *const u32).add(2 * i);
            (
                f32::from_bits(at.read_volatile()),
                f32::from_bits(at.add(1).read_volatile()),
            )
        };
        assert_eq!(
            (y, z),
            (6.0, 7.0),
            "quantum {i}: the second stage read the first's word after it was set (stats {:?})",
            cache.stats()
        );
    }
    let stats = cache.stats();
    assert_eq!(
        (stats.failed_records, stats.failed_rerecords),
        (0, 0),
        "no recording failed on the device: {stats:?}"
    );
    assert_eq!(
        stats.replays + stats.records + stats.directs,
        2 * QUANTA as u64,
        "every stage run was one of the three: {stats:?}"
    );
    assert!(
        stats.replays * 4 >= 2 * QUANTA as u64 * 3,
        "most stage runs were real replays: {stats:?}"
    );
    assert_eq!(graph.live(), 0);
}

#[test]
fn sixteen_overlapping_quanta_of_replaying_stages_keep_their_order_across_lanes() {
    overlapping_quanta(16);
}

#[test]
fn thirty_two_overlapping_quanta_of_replaying_stages_keep_their_order_across_lanes() {
    overlapping_quanta(32);
}

/// Workers that run one key at once each get an instance of their own on a real device: they are held together inside the
/// passes, so a wait on a taken instance would never end, and every replay runs.
#[test]
fn workers_running_one_key_at_once_each_get_an_instance_and_every_replay_runs() {
    const N: usize = 6;
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let add = module.kernel("add_u32").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).clone();
    let cache = SharedGraphCache::<CudaGpu, u32>::with_capacity(32);
    let barrier = Barrier::new(N);

    struct Add {
        kernel: CudaKernel,
        word: u64,
        by: u32,
        barrier: *const Barrier,
    }
    // SAFETY: the barrier outlives the scoped threads that hold the pointer.
    unsafe impl Send for Add {}
    impl GraphBody<CudaGpu> for Add {
        fn enqueue<E: Enqueue<Kernel = CudaKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            // SAFETY: see the `Send` impl.
            unsafe { &*self.barrier }.wait();
            // SAFETY: the device word is live.
            unsafe {
                enq.launch(
                    &self.kernel,
                    Launch::linear(1, 1),
                    &Args::new()
                        .device(self.word)
                        .device(self.word)
                        .arg(self.by)
                        .arg(1u32),
                )
            }
        }
    }

    let round = |expect: Ran, warm: bool| {
        let ran = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..N)
                .map(|t| {
                    let (gpu, lane, cache, add, barrier) = (&gpu, &lane, &cache, &add, &barrier);
                    scope.spawn(move || {
                        let mut hold = GraphHold::new();
                        let mut body = Add {
                            kernel: add.clone(),
                            word: block.addr + 4 * t as u64,
                            by: 1,
                            barrier,
                        };
                        let ran = if warm {
                            cache.warm(gpu, lane, 7, &mut body, &mut hold).unwrap()
                        } else {
                            cache.run(gpu, lane, 7, &mut body, &mut hold).unwrap()
                        };
                        (ran, hold)
                    })
                })
                .collect();
            threads
                .into_iter()
                .map(|t| t.join().unwrap())
                .collect::<Vec<_>>()
        });
        assert!(ran.iter().all(|(r, _)| *r == expect));
        // The holds are kept: the device work they cover has not been waited for yet.
        ran.into_iter().map(|(_, hold)| hold).collect::<Vec<_>>()
    };
    let recorded = round(Ran::Recorded, true);
    assert_eq!(cache.len(), N);
    let replayed = round(Ran::Replayed, false);
    assert_eq!(
        cache.len(),
        N,
        "each worker had an instance: none was added"
    );
    let host = pinned.word();
    for t in 0..N {
        let (_, marker) = lane
            .submit_marked(|q| {
                // SAFETY: the pinned block holds the words; the device words are live.
                unsafe { q.copy_to_host(host.bytes().add(4 * t), block.addr + 4 * t as u64, 4) }
            })
            .unwrap();
        assert!(wait_until(Duration::from_secs(10), || lanes
            .queues
            .reached(marker)));
    }
    for t in 0..N {
        // SAFETY: the copy ended.
        let seen = unsafe { ((host.bytes() as *const u32).add(t)).read_volatile() };
        assert_eq!(
            seen, 2,
            "worker {t}: its recording ran once and its replay ran once"
        );
    }
    // The work ended: now the holds may go.
    drop((recorded, replayed));
}

/// A key that covers every argument may ask for a hit to replay the recording as it is: on a real device the words end
/// as they do when the same units run eagerly (the cache off).
#[test]
fn hits_replayed_as_recorded_give_the_results_of_the_eager_run() {
    const UNITS: u32 = 5;
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let add = module.kernel("add_u32").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).clone();

    struct Add {
        kernel: CudaKernel,
        word: u64,
    }
    impl GraphBody<CudaGpu> for Add {
        fn enqueue<E: Enqueue<Kernel = CudaKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            // SAFETY: the device word is live.
            unsafe {
                enq.launch(
                    &self.kernel,
                    Launch::linear(1, 1),
                    &Args::new()
                        .device(self.word)
                        .device(self.word)
                        .arg(3u32)
                        .arg(1u32),
                )
            }
        }
    }

    // Word 0 runs through the cache with the option on; word 1 runs eagerly.
    let run_units = |t: u64, cache: &SharedGraphCache<CudaGpu, u32>| {
        let mut hold = GraphHold::new();
        let mut body = Add {
            kernel: add.clone(),
            word: block.addr + 4 * t,
        };
        let mut ran = Vec::new();
        for unit in 0..UNITS {
            ran.push(if unit == 0 {
                cache.warm(&gpu, &lane, 7, &mut body, &mut hold).unwrap()
            } else {
                cache.run(&gpu, &lane, 7, &mut body, &mut hold).unwrap()
            });
        }
        (ran, hold)
    };
    let cached = SharedGraphCache::<CudaGpu, u32>::with_capacity(4);
    cached.set_replay_as_recorded(true);
    let (ran, hold) = run_units(0, &cached);
    assert_eq!(ran[0], Ran::Recorded);
    assert!(ran[1..].iter().all(|r| *r == Ran::Replayed), "{ran:?}");
    let eager = SharedGraphCache::<CudaGpu, u32>::with_capacity(4);
    eager.set_enabled(false);
    let (ran, hold_eager) = run_units(1, &eager);
    assert!(ran.iter().all(|r| *r == Ran::Direct));
    let host = pinned.word();
    for t in 0..2usize {
        let (_, marker) = lane
            .submit_marked(|q| {
                // SAFETY: the pinned block holds the words; the device words are live.
                unsafe { q.copy_to_host(host.bytes().add(4 * t), block.addr + 4 * t as u64, 4) }
            })
            .unwrap();
        assert!(wait_until(Duration::from_secs(10), || lanes
            .queues
            .reached(marker)));
    }
    // SAFETY: the copies ended.
    let seen = |t: usize| unsafe { ((host.bytes() as *const u32).add(t)).read_volatile() };
    assert_eq!(seen(0), 3 * UNITS);
    assert_eq!(seen(0), seen(1), "as the eager run");
    drop((hold, hold_eager));
}

/// Under contention a replay never misses a stocked stream: a take that scanned past a handle another worker moved
/// retries instead of missing (a miss makes a stream, events and a box on the frame path), and a give always lands. The
/// lane is stocked with exactly one stream per worker first, so at most six streams are ever held and a correct pool
/// never has to make one: the count is six before the rounds and six after them, whatever the interleaving.
#[test]
fn six_workers_replaying_on_a_lane_stocked_with_six_streams_make_no_other_stream() {
    const N: usize = 6;
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = words(&gpu, 4 * N);
    let add = module.kernel("add_u32").unwrap();
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).clone();
    let cache = SharedGraphCache::<CudaGpu, u32>::with_capacity(32);
    lane.stock_forks(N).unwrap();
    assert_eq!(lane.forks_made(), N);

    struct Add {
        kernel: CudaKernel,
        word: u64,
    }
    impl GraphBody<CudaGpu> for Add {
        fn enqueue<E: Enqueue<Kernel = CudaKernel>>(
            &mut self,
            enq: &mut E,
        ) -> Result<(), GpuError> {
            // SAFETY: the device word is live.
            unsafe {
                enq.launch(
                    &self.kernel,
                    Launch::linear(1, 1),
                    &Args::new()
                        .device(self.word)
                        .device(self.word)
                        .arg(1u32)
                        .arg(1u32),
                )
            }
        }
    }
    let rounds = |count: usize| {
        std::thread::scope(|scope| {
            for t in 0..N {
                let (gpu, lane, cache, add) = (&gpu, &lane, &cache, &add);
                scope.spawn(move || {
                    let mut body = Add {
                        kernel: add.clone(),
                        word: block.addr + 4 * t as u64,
                    };
                    for _ in 0..count {
                        let mut hold = GraphHold::new();
                        let (ran, _marker) = loop {
                            match lane
                                .submit_marked(|_| cache.run(gpu, lane, 3, &mut body, &mut hold))
                            {
                                Ok(done) => break done,
                                Err(GpuError::Busy) => std::thread::yield_now(),
                                Err(other) => panic!("{other}"),
                            }
                        };
                        assert!(matches!(ran, Ran::Direct | Ran::Recorded | Ran::Replayed));
                    }
                });
            }
        });
    };
    rounds(1_560);
    let stats = cache.stats();
    assert_eq!(
        (stats.failed_records, stats.failed_rerecords),
        (0, 0),
        "no recording failed on the device: {stats:?}"
    );
    assert_eq!(
        lane.forks_made(),
        N,
        "no stream was made beyond the stocked six: a take missed one (stats {stats:?})"
    );
    assert!(stats.replays > 1_000, "{stats:?}");
}

/// A replay on a lane whose launch succeeded but whose join failed has queued the graph: the hold keeps the recording's
/// values all the same (a later wait or the release of the quantum may free what the work reads). A replay that fails
/// before the launch queues nothing and leaves the hold as it was. On a real driver the failed join is made by the test
/// hook.
#[test]
fn a_replay_that_fails_after_its_launch_keeps_the_recordings_values_in_the_hold() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (_mem, block) = device_word(&gpu);
    let add = module.kernel("add_u32").unwrap();
    let pinned = Pinned::new(&gpu);
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).clone();
    let token = Arc::new(());
    let mut record_hold = GraphHold::new();
    let mut graph = gpu
        .record_on(&[&*lane], &mut record_hold, |seq| {
            seq.submit(0, |enq| {
                enq.keep(Box::new(token.clone()));
                // SAFETY: the device word is live.
                unsafe {
                    enq.launch(
                        &add,
                        Launch::linear(1, 1),
                        &Args::new()
                            .device(block.addr)
                            .device(block.addr)
                            .arg(1u32)
                            .arg(1u32),
                    )
                }
            })
        })
        .unwrap();
    let settle = || {
        let (_, marker) = lane.submit_marked(|_| Ok(())).unwrap();
        assert!(wait_until(Duration::from_secs(10), || lanes
            .queues
            .reached(marker)));
    };
    // The recording's own work ends, then the record's hold goes: only the graph holds the value.
    settle();
    record_hold.release();
    assert_eq!(Arc::strong_count(&token), 2, "the test and the graph");

    let mut hold = GraphHold::new();
    graph.fail_next_join();
    let result = graph.replay_on(&lane, &[], &mut hold);
    assert!(
        matches!(
            result,
            Err(GpuError::Call {
                call: "cuEventRecord",
                ..
            })
        ),
        "{:?}",
        result.map(|_| ())
    );
    assert!(
        !hold.is_empty(),
        "the graph was launched: the hold keeps what it reads"
    );
    // The graph sits on the private stream, which the lane did not join: no marker covers it, so the device is
    // unrecoverable and the values are never freed.
    assert!(gpu.poisoned().is_some(), "the device is unrecoverable");
    assert_eq!(lane.forks_made(), 1);
    assert!(
        graph.replay_on(&lane, &[], &mut GraphHold::new()).is_err(),
        "later work is refused"
    );
    drop(graph);
    hold.release();
    // The lane's own work still ends (a marker is refused on a poisoned device, so give the device time instead).
    std::thread::sleep(Duration::from_millis(200));
    assert_eq!(
        Arc::strong_count(&token),
        2,
        "the leaked handle keeps the value alive: it never falls to the test's own"
    );
    drop(pinned);
}

/// A library's private stream joined back into the lane fails after work was queued on it: the lane never waited for
/// that work, so the device is unrecoverable and the stream is never given back, in `submit` as in `submit_held`.
#[test]
fn a_failed_join_of_a_lent_private_stream_makes_the_device_unrecoverable() {
    let Some(gpu) = gpu() else { return };
    let lanes = lanes(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).clone();
    // A join that succeeds gives the stream back and leaves the device usable.
    lane.submit(|q| {
        assert!(q.raw_stream().is_some());
        Ok(())
    })
    .unwrap();
    assert!(gpu.poisoned().is_none());
    assert_eq!(lane.forks_made(), 1);

    lane.fail_next_join();
    let result = lane.submit(|q| {
        assert!(q.raw_stream().is_some());
        Ok(())
    });
    assert!(
        matches!(
            result,
            Err(GpuError::Call {
                call: "cuEventRecord",
                ..
            })
        ),
        "{:?}",
        result.map(|_| ())
    );
    assert!(gpu.poisoned().is_some(), "the device is unrecoverable");
    assert!(lane.submit(|_| Ok(())).is_err(), "later work is refused");
}
