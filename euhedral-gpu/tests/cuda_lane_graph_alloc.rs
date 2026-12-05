//! A stage that replays a cached graph on its shared lane allocates nothing per run or per quantum once warm: the
//! update of the instance, the replay, the marker, the wait on another lane's marker, the hold of what the work reads, the
//! graph's frames and its boundary. This binary counts every
//! allocation of the process, so it holds the one test that counts and runs alone; it skips, passing, when no driver or
//! device is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "the test thread is not a lattice worker: it pumps frames and yields while the device runs, and a quantum's \
              held values sit behind a lock the test owns"
)]

#[path = "common/skip.rs"]
mod skip;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_gpu::cuda::{CudaGpu, CudaKernel, CudaModule, CudaQueue};
use euhedral_gpu::{
    Args, Enqueue, GpuError, GraphBody, GraphHold, Lane, Launch, Module, SharedGraphCache,
    StreamOptions, open_shared_lanes,
};
use euhedral_graph::{
    Clock, DEFAULT_RETRY_BACKSTOP, EdgeKind, GraphRuntime, LaneId, Stage, StageCx, StageError,
    StageGraph, StageGraphSpec, StageSpec, Submitted,
};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the counter is an atomic.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const OPS: &str = include_str!("kernels/ops.cu");
const OPS_PTX: &[u8] = include_bytes!("kernels/ops.ptx");

fn module(gpu: &Arc<CudaGpu>) -> Option<CudaModule> {
    if gpu.driver_version() >= 13010 {
        Some(
            CudaModule::from_image(gpu, OPS_PTX)
                .expect("the prebuilt test kernels load on a 13.1 driver"),
        )
    } else {
        match CudaModule::from_source(gpu, OPS, &Default::default()) {
            Ok(module) => Some(module),
            Err(e) => {
                skip::skip(format_args!("no way to compile the test kernels ({e})"));
                None
            }
        }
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

/// A frame the graph's source holds; else a request of the source, which delivers its
/// frame to the receiver's queue.
fn refill(source: &dyn LatticeSource) -> Option<FrameBox> {
    let mut frame = None;
    source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
    if frame.is_none() {
        source.request(1);
    }
    frame
}

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

thread_local! {
    static ARGS: std::cell::RefCell<Args> = std::cell::RefCell::new(Args::new());
}

struct Counted(Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

/// What a quantum is: the device word its stages add to, and what they hold for their work until the hooks.
struct Work {
    word: u64,
    /// One hold per stage: a second run into one hold would allocate its list.
    holds: [Mutex<GraphHold>; 2],
}

/// The sequence: one launch with this unit's arguments, and a value kept for it (made only when it is kept).
struct Add {
    kernel: CudaKernel,
    word: u64,
    freed: Arc<AtomicUsize>,
}

impl GraphBody<CudaGpu> for Add {
    fn enqueue<E: Enqueue<Kernel = CudaKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        // The arguments are rewritten in place in a container this worker keeps: a pass allocates nothing.
        ARGS.with_borrow_mut(|args| {
            args.clear();
            args.push_device(self.word)
                .push_device(self.word)
                .push(1u32)
                .push(1u32);
            // SAFETY: matching arguments over a live device word.
            unsafe { enq.launch(&self.kernel, Launch::linear(1, 1), args) }
        })?;
        enq.keep_with(|| Counted(self.freed.clone()));
        Ok(())
    }
}

/// A stage that waits for the markers it was given, runs a cached graph on its lane inside its marker (a refusal comes
/// before the run), and releases what the work reads in its hook.
struct Replays {
    cache: Arc<SharedGraphCache<CudaGpu, u32>>,
    gpu: Arc<CudaGpu>,
    kernel: CudaKernel,
    key: u32,
    slot: usize,
    freed: Arc<AtomicUsize>,
    hooks: Arc<AtomicUsize>,
}

impl Stage<Work, CudaQueue> for Replays {
    fn run(&self, work: &Work, cx: &StageCx<'_, CudaQueue>) -> Result<Submitted, StageError> {
        let lane = cx.lane_handle().expect("a stage with a lane");
        let mut body = Add {
            kernel: self.kernel.clone(),
            word: work.word,
            freed: self.freed.clone(),
        };
        let mut hold = work.holds[self.slot]
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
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
        work.holds[self.slot]
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .release();
        self.hooks.fetch_add(1, Ordering::Release);
    }
}

#[test]
fn warm_stages_replay_cached_graphs_and_quanta_run_without_allocating() {
    let Ok(gpu) = CudaGpu::open(0) else {
        skip::skip(format_args!("no CUDA device: skipped"));
        return;
    };
    let Some(module) = module(&gpu) else {
        skip::skip(format_args!("no kernel module: skipped"));
        return;
    };
    let mem = euhedral_memory::cuda::DeviceMemory {
        device: gpu.device().clone(),
        location: euhedral_memory::LocationId(0),
    };
    let buf = euhedral_memory::Backend::alloc(&mem, 4096).unwrap();
    let add = module.kernel("add_u32").unwrap();
    let specs = [
        ("a", StreamOptions::default()),
        ("b", StreamOptions::default()),
    ];
    let lanes = open_shared_lanes(&gpu, &specs).unwrap();
    let queue = MpscQueue::<FrameBox>::bounded(1024);
    let mut frames: Consumer<FrameBox, Single> = queue.consumer();
    let mut spec = StageGraphSpec::new();
    let first = spec.stage(StageSpec {
        name: "first",
        lanes: vec![LaneId(0)],
    });
    let second = spec.stage(StageSpec {
        name: "second",
        lanes: vec![LaneId(1)],
    });
    spec.edge(first, second, EdgeKind::Submission).unwrap();
    let retired = Arc::new(AtomicUsize::new(0));
    let counted = retired.clone();
    let cache = Arc::new(SharedGraphCache::<CudaGpu, u32>::new());
    let freed = Arc::new(AtomicUsize::new(0));
    let hooks = Arc::new(AtomicUsize::new(0));
    let stage = |key: u32, slot: usize| {
        Arc::new(Replays {
            cache: cache.clone(),
            gpu: gpu.clone(),
            kernel: add.clone(),
            key,
            slot,
            freed: freed.clone(),
            hooks: hooks.clone(),
        }) as Arc<dyn Stage<Work, CudaQueue>>
    };
    let graph = StageGraph::new_unattached(
        spec,
        vec![stage(1, 0), stage(2, 1)],
        GraphRuntime {
            lanes: lanes.pool.clone(),
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |_, _| {
            counted.fetch_add(1, Ordering::Release);
        },
    )
    .unwrap();
    let source = graph.source().expect("an unattached graph has a source");
    source
        .clone()
        .add_downstream(Arc::new(Collect(queue.producer())));
    let mut started = 0usize;
    // One hang guard over the whole test: a device that never retires its quanta fails the test by name.
    let deadline = Instant::now() + Duration::from_secs(300);
    let stage_runs = || {
        let stats = cache.stats();
        stats.directs + stats.records + stats.replays
    };
    // Starts `count` quanta at once (they overlap on the lanes and in the pools) and pumps until all of them retired.
    // A batch has at most `count` runs, frames out at once. With `hold`, nothing is reaped
    // until every quantum of the batch is framed; a device callback may retire some of them meanwhile.
    let mut batch = |count: usize, hold: bool| {
        for _ in 0..count {
            let work = Work {
                word: buf.addr,
                holds: [Mutex::default(), Mutex::default()],
            };
            let _ = graph.start(work, None::<euhedral_graph::ExternalEdge>, Some(0));
            started += 1;
        }
        if hold {
            loop {
                let mut frame = frames.poll();
                if frame.is_none() {
                    source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
                }
                if frame.is_none() {
                    source.request(1);
                    frame = frames.poll();
                }
                let Some(frame) = frame else { break };
                run_frame(frame);
            }
            // Nothing is left to run: every stage ran, and each quantum not yet retired waits for its retirement.
            assert_eq!(
                stage_runs(),
                2 * started as u64,
                "every stage of the held batch ran"
            );
            assert_eq!(
                graph.live(),
                started - retired.load(Ordering::Acquire),
                "each quantum not yet retired is parked on its retirement"
            );
        }
        while retired.load(Ordering::Acquire) < started {
            assert!(
                Instant::now() < deadline,
                "quanta never retired ({}/{started})",
                retired.load(Ordering::Acquire)
            );
            while let Some(frame) = frames.poll() {
                run_frame(frame);
            }
            if let Some(frame) = refill(&*source) {
                run_frame(frame);
            }
        }
    };
    // Warm-up: the first sighting of a key runs directly, the second records, and the pools fill for both shapes.
    // The eight-at-once batches are held, so the pools grow to the window's peak here.
    for _ in 0..200 {
        batch(1, false);
    }
    for _ in 0..25 {
        batch(8, true);
    }
    // The most allocations a window may make. Each takes the number of wait-heap doublings it may still owe.
    let measure = |what: &str, owed: usize, run: &mut dyn FnMut()| {
        let before = ALLOCATIONS.load(Ordering::Relaxed);
        run();
        let allocated = ALLOCATIONS.load(Ordering::Relaxed) - before;
        assert!(
            allocated <= owed,
            "{allocated} allocations over {what} of two stages that replay a cached graph, mark, hold what the work \
             reads and release it in their hook"
        );
    };
    // One quantum at a time never waits behind another: nothing is owed.
    measure("2000 quanta, one at a time", 0, &mut || {
        for _ in 0..2_000 {
            batch(1, false);
        }
    });
    // Eight at once, a frame waits in a per-stream wait heap only when the device has not reached its marker when the
    // worker visits it, so how deep a heap gets depends on how far the device runs behind the host: a depth no warm-up
    // can force. A heap that meets a new depth doubles once (4, 8, 16: at most three steps for the sixteen frames that
    // eight quanta of two stages put in flight, in at most two heaps). A per-run or per-quantum allocation would count
    // in the thousands.
    measure("2000 quanta, eight in flight at once", 6, &mut || {
        for _ in 0..250 {
            batch(8, false);
        }
    });
    assert_eq!(
        hooks.load(Ordering::Acquire),
        2 * (200 + 25 * 8 + 2_000 + 2_000),
        "every stage's hook ran once"
    );
    let stats = cache.stats();
    assert_eq!(
        stats.directs, 2,
        "the first sighting of each key ran directly"
    );
    assert_eq!(
        stats.records, 2,
        "one instance per key: a single thread runs one stage at a time, and an instance goes back once its replay is \
         enqueued"
    );
    assert_eq!(
        stats.replays,
        2 * (200 + 25 * 8 + 2_000 + 2_000) - 4,
        "every other stage run was a real replay"
    );
    assert_eq!(
        freed.load(Ordering::Relaxed),
        2,
        "the two direct runs' values went with their holds; the instances still own the recordings' values"
    );
    drop(graph);
    drop(cache);
    assert_eq!(
        freed.load(Ordering::Relaxed),
        4,
        "the recordings' values were dropped with the instances, once, and no hold kept one"
    );
}
