# euhedral-gpu

Asynchronous, backend-neutral GPU access for the RustEE control plane. A lattice worker can:
- submit kernels and copies to a stream, without ever waiting for the device;
- order work across streams on the device with markers;
- learn that work retired as an ordinary frame;
- load kernels the application brings with it, from source or from a prebuilt image;
- record a recurring sequence of submissions once and replay it.

**Documentation.** See [`../wiki/using/memory-and-gpu/INDEX.md`](../wiki/using/memory-and-gpu/INDEX.md) for application usage and teardown contracts, and [`../wiki/internals/crates/euhedral-gpu/INDEX.md`](../wiki/internals/crates/euhedral-gpu/INDEX.md) for this crate's implementation internals.

It builds on [`euhedral-core`](../euhedral-core) (frames), [`euhedral-graph`](../euhedral-graph) (`Timeline`, `Marker` and `LanePool`), [`euhedral-memory`](../euhedral-memory) (the CUDA driver, device and allocations) and [`euhedral-hashing`](../euhedral-hashing). It sits at Layer 6 of the workspace alongside [`euhedral-io`](../euhedral-io) (see the [workspace README](../README.md#crates)).

## Modules

| Module | Main types |
|---|---|
| [`api`](src/api.rs) | The traits: `Gpu`, `Stream`, `Lane`, `LaneEnqueue`, `Enqueue`, `Module`, `Kernel`, `Sequence`, `Graph`; `RetireTicket`, `DeviceAttributes` (`Gpu::attributes`), `StreamOptions`, `StreamPriority`, `CompileOptions`, `KernelOptions`, `Rerecorded`, `Span` (timed spans, `Stream::span_*`). |
| [`lanes`](src/lanes.rs) | `open_shared_lanes`: a device's lanes as a typed pool that any worker submits to (`SharedLanes`), for an ordered `WorkPool` over its lanes. |
| [`cuda::texture`](src/cuda/texture.rs) | `TexObject`, `View`: texture objects over pitched device memory (filter, address and coordinate modes). |
| [`tensor_map`](src/tensor_map.rs), [`cuda::tensor_map`](src/cuda/tensor_map.rs) | `TensorMap`, `TiledMap`: the tensor map a kernel takes by value for the Tensor Memory Accelerator (compute capability 9.0 and newer); `TensorMap::tiled` encodes one, `TensorMap::fake` (feature `fake`) stands in without a driver. |
| [`graph_cache`](src/graph_cache/mod.rs) | `GraphCache`: an owned lane's graphs by key (`&mut self`, not thread safe); `SharedGraphCache`: the same through a shared lane for any number of workers (`Send + Sync`); `EvictionPolicy`, `LruEviction` (default), `LfuEviction`, `CacheCore`, `KeyStates`, `GraphBody`, `Ran`. |
| [`hold`](src/hold.rs) | `GraphHold`: what the work of a run on a shared lane reads, held by the caller until the work ended. |
| [`args`](src/args.rs) | `KernelArg`, `Args` (the typed argument builder, rewritable in place), `Launch` (geometry and the programmatic-launch flag), `Dim3`. |
| [`error`](src/error.rs) | `GpuError`, the one error type. |
| [`poison`](src/poison.rs) | `Poison`: a device's first fault, set once. |
| [`shape`](src/shape.rs) | `Fingerprint`, `ShapeHasher`, `CopyKind`. |
| [`retire`](src/retire.rs) | `retire_into`: a retirement whose continuation waits in a work pool and runs on a worker once the device's callback marks it. `OnceFrame` (the core frame, re-exported) runs an `FnOnce(bool)` that owns what it carries: `true` when it ran, `false` when an executor skips it because it was killed; nothing on any other end without running. |
| [`event_pool`](src/event_pool/mod.rs) | `EventPool`, `EventQuery`, `SlotReservation`, `EventPin`: lock-free pool of reusable event slots with monotonic marker numbers and reference-counted pins (`Send + Sync`). |
| [`module_cache`](src/module_cache.rs) | `ModuleCache`, `CacheKey`, `cache_key`: compiled modules keyed by a content hash. |
| [`fake`](src/fake/mod.rs) (feature `fake`) | `FakeGpu`, a stepped device with no wall clock, and its streams, modules and graphs. |
| [`cuda`](src/cuda/mod.rs) (feature `cuda`) | `CudaGpu`, `CudaStream`, `CudaModule`, `CudaKernel`, `CudaGraph`, `Nvrtc`. |

## Key concepts

- **Streams are lanes, and ownership replaces locking.**
  - `Gpu::open_lanes` opens streams as the lanes of a new `LanePool` and returns one *submitter* per lane. `Gpu::open_lanes_at` opens them at lane ids a `LanePoolBuilder` reserved, with options per lane (the marker ring, and the **stream priority**). A stream is
    split in two. Its **queue** (`Timeline`: `id`, `completed`, `name`) is shared and `Sync`. Its **submitter** (`Stream`) is `Send` and not `Sync`, with exactly one owner.
  - Everything that enqueues takes `&mut`: `submit`, `mark`, `await_marker`, `arm_retirement_into`, `confirm_retired`, and
    `Graph::replay`. A call on a stream from inside its own `submit` does not compile.
  - In RustEE's model the owner is a `LatticeSource`. Work for a lane from other frames reaches its source through an
    `MpscQueue`, or the submitter is handed from frame to frame inside a chain,
    which is what `retire_into` does, or the work runs on another lane.
  - Enqueue operations (`launch`, the copies, `memset`) are `unsafe fn`s, as `euhedral_memory::Copier::start` is: a
    kernel or a copy can touch any device-visible memory.
- **Shared lanes: any worker submits.** A stage of a stage graph submits to the lane it was given, from whichever worker
  runs it. `Stream::shared()` is the lane's shared handle
  (`Lane`: `CudaQueue`, `FakeQueue`): it offers `submit`, `submit_marked`, `submit_marked_after` and `mark` through `&self`, plus
  `LaneControl` (`await_marker`, `notify_retired`, `confirm_retired`). `open_shared_lanes` opens a device's lanes as a `LanePool` typed over the lane, which a `StageGraph<Q, L>` takes
  as its runtime's lanes, so a stage reaches its lane with `cx.lane_handle()` and returns the marker of its work in
  `Submitted::marker`.
  - **Submit.** A submission's operations are contiguous on the stream, but another worker's submission may come between two calls of one submission.
  - **Mark** records after all the work submitted so far, which may include another worker's: that only over-waits.
    `submit_marked` and `submit_marked_after` claim the marker before the work, so a full ring (`Err(Busy)`) is learned before any work is in and a retried
    stage submitted nothing. `submit_marked_after(waits, f)` validates all `waits` up front, so an `Err(Invalid)` or `Err(Busy)` leaves no waits on the
    lane.
  - **Retirement.** `notify_retired(slot)` stores the status of the work before it in that `RetireSlot`, so parties arming on
    one lane never read each other's retirement. The slot outlives a lane that is dropped first. A stage graph's frame waits
    for the slot in its work pool and is released once the work retires; nothing polls for it.
  - **Library calls.** `LaneStream::raw_stream()` on the closure's enqueue handle lends the lane's driver stream (a `RawStream<'_, R>`, which is `!Send`, so it stays inside the closure and on the calling thread), for library calls that
    enqueue on a stream of their own accord. What the
    library does with the stream is the caller's contract (see `LaneStream`).
  - **Held values.** A shared lane keeps none. What a submission's work reads (a host buffer a copy reads) is held by the
    stage and released in the stage's `retired` hook, which runs once the stage's device work ended.
  - The owned `Stream` is unchanged.
- **Markers across streams.** `mark()` records a marker after the work submitted so far; `await_marker(m)` orders later
  work behind it on the device, and the host does not wait. `await_marker`
  refuses a marker of a queue that is not in the stream's pool with `Err(Invalid)`. Each CUDA stream has `StreamOptions::markers`
  markers in flight (default 256). `mark()` returns `Err(Busy)` rather than reuse a marker that has not completed, and never waits; an
  await on a marker that already completed adds no device wait.
- **Retirement.**
  - A retirement is a completion point after the work submitted so far. The driver's callback fills a `RetireSlot`;
    whoever waits for the retirement reads the slot, and nothing polls for it. `arm_retirement_into(&slot)` arms one on an
    owned `Stream` and returns its sequence number. It gives no ticket, so it never releases values kept with
    `Enqueue::keep`: a stream that keeps values uses `retire_into`.
  - **Device-error contract.** A retirement on the faulting stream or context gets **exactly one** status: `0` on success or
    the backend's non-zero device error status on a fault. A retirement that waits behind another lane's faulted marker may
    get none, and nothing looks for it: the user's health check (`LanePool::declare_dead`) ends the wait, and the slot then
    has no status (`RetireSlot::status` is `None`), which reads as failed (`POISONED_STATUS` in a `retire_into` ticket).
    `LaneControl::notify_retired` refuses new arms once the device is poisoned. Both the CUDA backend and the `fake`
    backend uphold this contract.
  - The CUDA backend needs the driver's `cuStreamAddCallback` entry point (every CUDA 13 driver exports it); a driver without it is a
    `GpuError::Load` ("libcuda: no cuStreamAddCallback"), not a panic.
  - `retire_into_with` carries extra state with the stream and returns it on failure.
  - Dropping a submitter is a shutdown call (it waits for the device and its callbacks): drop it in the
    owning source's lifecycle stop path, and let a continuation hand the stream back to that source instead of dropping it.
  - `confirm_retired(ticket)` returns the device failure behind the ticket (`DeclaredDead` when the device was declared dead and no callback ended the retirement), or `None`. It releases the values kept with `Enqueue::keep`, so the host buffers a copy reads live until the retirement is
    confirmed. Settling a ticket on another stream than the one that armed it is `Some(Invalid)` and releases nothing.
  - `retire_into(stream, &pool, dead_letters, |stream, ticket, pool| ...)` arms a retirement whose continuation waits in
    `pool`, a `RetirePool<S, T>` built with `retire_pool_spec::<S, T>` over the lanes' `LanePool`. A pool has one state class: `()` for
    `retire_into`, `T` for `retire_into_with` (state `T`). The device's callback only marks the
    retirement arrived; the continuation is released from the pool and runs on a worker, never on the driver's thread.
    `dead_letters` is an optional `DeadLetterHandle`. The submitter **travels with its continuation**: it is taken by
    value and handed to the closure with the ticket and the pool (to arm the next retirement), so the frame that
    continues the work owns the stream and its kept values. The closure returns nothing. A submission finishing never
    counts as completion. The call refuses, with the stream and state in the error and nothing armed, a stream of
    another lane pool, or a completed pool. A device already poisoned when
    `retire_into` is called releases the continuation at once with `POISONED_STATUS`. Keep the pool alive until its continuations have run. A continuation whose pool is gone (or whose source completed
    first) goes to the dead-letter handle when one is set, and is dropped otherwise. A dead-letter handler downcasts the
    letter to `Continuation<S, T>` and calls `take()`: it gets the stream and the state back, and dropping the emptied
    letter destroys nothing and sends nothing. A take of an emptied letter returns `None` and changes nothing. The retirement may not have arrived: keep the state
    with the stream until the stream is dropped or a later retirement on it is confirmed. The handler runs on a worker; a stream
    dropped there waits for the device, so hand it to its owner instead. The call is thread safe.
- **Kernels from outside.** A `Module` loads from `from_source` or from `from_image`; the crate enumerates no kernels.
  - `from_source` compiles CUDA C with NVRTC for the device's exact architecture (or PTX for the newest architecture
    NVRTC knows; `CompileOptions::arch_specific` asks for the architecture-specific
    machine code instead, and is an error naming the architecture when NVRTC does not list it), with the options, include paths and in-memory headers of
    `CompileOptions`. With `cache_dir` set, the result is cached on disk. A cache entry that will not load is rebuilt.
  - `from_image` takes PTX, a cubin or a fatbin that the application produced in its own build. No NVRTC is needed.
  - NVRTC is loaded at run time. The search order on Linux is the
    explicit `CompileOptions::compiler`, then `EUHEDRAL_NVRTC`, then the loader's own search, then `$CUDA_HOME/lib64`,
    `$CUDA_PATH/lib64`, `/usr/local/cuda/lib64` and `/usr/local/cuda-*/lib64`. On Windows it is the explicit path,
    `EUHEDRAL_NVRTC`, `nvrtc64_130_0.dll` and `nvrtc64_120_0.dll` found through the absolute entries of `PATH`
    (the working directory is never searched), then `bin\x64` and `bin` of
    `%CUDA_HOME%` and `%CUDA_PATH%`.
  - `Module::kernel(name)` looks a kernel up by its unmangled symbol (declare kernels `extern "C"`). `Args` packs the
    arguments (`Args::new().device(addr).arg(2.5f32)`); where the driver reports the kernel's parameter sizes, a launch
    with arguments that do not fit is `Err(Args)` before the driver sees it.
  - `Module::kernel_with(name, KernelOptions { max_dynamic_shared_bytes })` opts the kernel in, once at the lookup, to
    more dynamic shared memory than the driver's default; a launch above the kernel's limit is `Err(Invalid)` naming
    the kernel, the bytes and the limit.
  - `Module::image_bytes()` reports the byte length of the loaded image, and
    `Kernel::local_bytes_per_thread()` reports static per-thread local memory. On the fake backend, `FakeGpu::define_with_local_bytes`
    configures a kernel's per-thread local memory.
  - `Kernel::occupancy(block_threads, dynamic_shared_bytes)` queries the maximum number of active blocks that can
    reside concurrently on one multiprocessor. It returns
    `Ok(0)` when a configuration cannot reside on a multiprocessor and refuses `block_threads == 0` or
    `block_threads > i32::MAX as u32` with `Err(GpuError::Invalid(_))`. On CUDA it calls
    the driver, so query it at setup or planning time rather than on the hot submission path. On the
    fake backend it is modeled from `DeviceAttributes` and the kernel's dynamic shared limit,
    and `FakeGpu::set_kernel_occupancy` overrides the model per kernel name for tests.
- **Recurring sequences.**
  - `Gpu::record(&mut [&mut a, &mut b], |q| ...)` runs the closure once for real and records it. The same code path then serves
    `fingerprint` (a probe: nothing reaches the device) and `update` (new argument values: launch *n* of the update
    is launch *n* of the recording).
  - The **shape** is the operations in order, their stream indexes, the `order` edges, kernel identities, launch
    geometry, argument layouts, and the parameters of copies and memsets. A sequence of another shape is
    `Err(ShapeChanged)` and applies nothing: call `rerecord` (see `Rerecorded`).
  - A failed capture is `Err(Capture)`, and the work itself ran regardless.
  - A replay is one submission on the stream it is launched on; its lane marker is that stream's `mark()` afterwards.
    A replay with the arguments of an update does not touch a replay in flight.
  - Host memory that a recorded copy reads is read again by every replay: use pinned memory, and hand it to the
    recording with `Enqueue::keep`. Every pointer a recording names must stay valid for every replay until the graph
    drops. A replay in flight survives the graph dropping; arm one retirement per replay. `replay` takes
    `&mut` the graph: the owner of the graph decides which
    stream replays it, and a graph that several lanes need is one graph per lane. The recording's own run is a real run too, so a failed recording, or a graph dropped right after `record`, leaves the run its buffers.
  - **Graph caches and eviction.** `GraphCache<G, K, E = LruEviction<K>>` (single-owner, `&mut self`, not thread safe) and
    `SharedGraphCache<G, K, E = LruEviction<K>>` (thread safe, `Send + Sync`) cache recorded graphs by key. Both default to
    `LruEviction` (least recently used). Pass `LfuEviction` (least frequently used, breaking ties by least recently used)
    or any custom `EvictionPolicy<K>` implementation to `with_eviction`, `with_capacity_and_eviction`, or
    `SharedGraphCache::with_capacity_age_out_and_eviction`. `EvictionPolicy`, `LruEviction`, `LfuEviction`, `CacheCore`, and
    `KeyStates` are public and plain single-owner types (`&mut self`); `SharedGraphCache` provides synchronization around
    them (requiring `E: Send`).

```rust
use euhedral_gpu::fake::FakeGpu;
use euhedral_gpu::{GraphCache, LfuEviction, SharedGraphCache};

let owned = GraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(
    32,
    LfuEviction::with_capacity(32),
);
let shared = SharedGraphCache::<FakeGpu, u64, _>::with_capacity_age_out_and_eviction(
    32,
    256,
    LfuEviction::with_capacity(32),
)
.unwrap();
assert_eq!(owned.capacity(), 32);
assert_eq!(shared.capacity(), 32);
```
- **Failures are values.** A device fault (an illegal address, a launch failure) surfaces through `confirm_retired`
  as `Poisoned(cause)` and poisons the device: later calls return `Err(Poisoned(cause))` at once, and every marker
  reads as reached. A fault is sticky for the process, so recovery is a new process. Nothing panics on the lattice.
- **Build-time calls.** Module loading (compile, file reads, the driver's load), dropping a stream and dropping a
  graph block. Run them in the frame or item that needs them; a worker is a CPU. Keep them out of paths that run per item,
  and before the work they would stall starts: module loads and device frees also wait for the context's running kernels.

```rust
use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_gpu::fake::{FakeGpu, FakeModule};
use euhedral_gpu::{
    Args, CompileOptions, Enqueue, LaneEnqueue, Gpu, Launch, Module, Stream, StreamOptions, retire_into,
    retire_pool_spec,
};
use euhedral_graph::WorkPool;

// The worker's end of the pool's sources: the frames a request delivers wait here.
#[derive(Default)]
struct Inbox(Mutex<Vec<FrameBox>>);
impl LatticeTerminal for Inbox {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}
impl LatticeReceiver for Inbox {
    fn push(&self, frame: FrameBox) {
        self.0.lock().unwrap().push(frame);
    }
    fn on_complete(&self) {}
    fn on_error(&self, _: Failure) {}
}

// The fake device stands in for a real one; a kernel is a host closure registered by name.
let gpu = FakeGpu::new();
gpu.define("add1", |memory, _launch, args| {
    let word = memory.bytes_mut(args.read::<u64>(0).unwrap(), 4)?;
    let value = u32::from_le_bytes(word.try_into().unwrap()) + 1;
    word.copy_from_slice(&value.to_le_bytes());
    Ok(())
});
let module = FakeModule::from_source(&gpu, "// the kernels' source", &CompileOptions::default()).unwrap();
let add1 = module.kernel("add1").unwrap();
let (lanes, mut streams) = gpu.open_lanes(&["compute", "copy"], StreamOptions::default()).unwrap();
let buffer = gpu.alloc(4);
let mut out = [0u8; 4];

// Lane 0 launches and marks; lane 1 copies the result out behind that marker, on the device.
streams[0]
    .submit(|q| {
        // SAFETY: the kernel adds one to the word at `buffer`, a live allocation nothing else uses.
        unsafe { q.launch(&add1, Launch::linear(1, 1), &Args::new().device(buffer)) }
    })
    .unwrap();
let done = streams[0].mark().unwrap();
streams[1].await_marker(done).unwrap();
streams[1]
    .submit(|q| {
        // SAFETY: `out` lives until the run below ends.
        unsafe { q.copy_to_host(out.as_mut_ptr(), buffer, 4) }
    })
    .unwrap();

// The copy's retirement continues in a work pool over the lanes. The submitter travels with the continuation,
// which hands it back to its source: dropping a submitter waits for the device, so a continuation never drops one.
let pool = Arc::new(WorkPool::unattached(retire_pool_spec::<_, ()>(&lanes, 1)).unwrap());
let inbox = Arc::new(Inbox::default());
pool.sources()[0].clone().add_downstream(inbox.clone());
let returned = Arc::new(Mutex::new(None));
let copy_lane = streams.remove(1);
retire_into(copy_lane, &pool, None, {
    let returned = returned.clone();
    move |mut stream, ticket, _pool| {
        let failure = stream.confirm_retired(ticket);
        *returned.lock().unwrap() = Some((failure, stream));
    }
})
.unwrap_or_else(|e| panic!("{}", e.error));

// A fake device runs when it is stepped; a real one runs by itself. Here the loop is the worker.
gpu.run_until_idle();
// The callback marked the retirement arrived, so a request releases the continuation: the worker runs it.
pool.sources()[0].request(u64::MAX);
for frame in std::mem::take(&mut *inbox.0.lock().unwrap()) {
    DefaultExecutor::new().run(frame);
}
let (failure, copy_lane) = returned.lock().unwrap().take().expect("the continuation ran");
assert_eq!(failure, None); // retired, no failure
assert_eq!(u32::from_le_bytes(out), 1);
drop(copy_lane); // a shutdown call: made here, in the source's stop path, never in a frame
```

## Lanes under an ordered work pool

[`open_shared_lanes`](src/lanes.rs) opens a device's streams as one typed pool of lanes (`SharedLanes`), and any worker
submits to a lane (`Lane::submit_marked_after`). To run work on lanes in order, build an ordered `euhedral_graph::WorkPool`
(`WorkPoolSpec::with_ordered`) with one partition per lane: a frame submits to its lane's stream when it runs, offers its
successor behind the marker the submission returned, and a frame that must wait for a retirement holds its partition until
the callback arrives. Nothing in RustEE offers a frame again: a frame that hears `Busy` (the marker ring is full; nothing
was submitted) hands itself back to its caller, and the caller offers it again, at the back of its partition: order is
promised only after submission. A front frame that is killed leaves its partition before its callback arrives, so a
frame that holds memory the device still reads must carry no kill flag. Thread safe: any thread offers frames and any worker runs them.

```rust,no_run
use std::sync::{Arc, Mutex};
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::impls::FrameFactory;
use euhedral_gpu::fake::{FakeGpu, FakeStream};
use euhedral_gpu::{GpuError, Lane, LaneEnqueue, Stream, StreamOptions, open_shared_lanes};
use euhedral_graph::{Clock, Deferrable, LaneId, LanePool, Wait, WorkPool, WorkPoolSpec};

type FakeLane = <FakeStream as Stream>::Lane;

/// A frame that sets a device word on its lane when it runs.
struct Fill {
    lanes: Arc<LanePool<FakeLane>>,
    at: u64,
    /// The words whose frame heard `Busy`: nothing re-offers a frame, so the caller reads this and offers again.
    busy: Arc<Mutex<Vec<u64>>>,
}

impl Frame for Fill {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let at = self.at;
        // SAFETY: `at` is a live allocation of 4 bytes that only this frame touches.
        let submitted = self
            .lanes
            .lane(LaneId(0))
            .unwrap()
            .submit_marked_after(&[], |q| unsafe { q.memset(at, 7, 4) });
        // A marker comes back with the submission: offer the next frame behind it, or ask for a retirement.
        match submitted {
            Ok(_) => Ok(()),
            // Nothing was submitted: the caller offers this word again.
            Err(GpuError::Busy) => {
                self.busy.lock().unwrap().push(at);
                Ok(())
            }
            Err(e) => Err(FrameError::failed(e.to_string())),
        }
    }
}

// This frame never waits; a frame that does names where (`Wait::Timeline` for a marker, `Wait::Until` for a time).
impl Deferrable for Fill {
    fn wait(&self) -> Option<Wait> {
        None
    }

    fn is_ready(&self, _now: Instant) -> bool {
        true
    }
}

let gpu = FakeGpu::new();
let word = gpu.alloc(4);
let lanes = open_shared_lanes(&gpu, &[("compute", StreamOptions::default())]).unwrap();
// One ordered partition per lane. The readiness closure runs once per request of a partition: it is where the caller
// checks its device (see below).
let spec = WorkPoolSpec::new(1, 1, Clock::wall(), |_recycler| {
    FrameFactory::without_origin(
        |_, fill: Fill| TypedFrame::new(FrameHeader::new(0), fill),
        |fill, frame| **frame = fill,
    )
})
.with_ordered()
.with_readiness(|_partition, _limit, _release| {});
let work = WorkPool::unattached(spec).unwrap();
// Attach a receiver to each of `work.sources()` (`LatticeSource::add_downstream`); the lattice's workers then run the frame.
let busy = Arc::new(Mutex::new(Vec::new()));
let fill = Fill { lanes: lanes.pool.clone(), at: word, busy: busy.clone() };
assert!(work.offer(0, work.take_frame(fill)).is_ok());
// Later, after the workers ran the frame: offer again each word whose frame heard `Busy`, behind what is queued.
for at in std::mem::take(&mut *busy.lock().unwrap()) {
    let again = Fill { lanes: lanes.pool.clone(), at, busy: busy.clone() };
    assert!(work.offer(0, work.take_frame(again)).is_ok());
}
```

The device's health is the caller's. RustEE adds no polling and no fault query: a failed submission ends its frame with
the error, and a device fault that no callback reports is found by the caller's own check, run from the pool's readiness
closure (which a request of any partition calls): it asks the lanes' queues whether their work completed
(`Timeline::completed`, which poisons the device on a failed query) and, when `Gpu::poisoned` is set, calls
`declare_dead` on the pool. A declaration is the device's, not the view's: it reaches every waiter on the device,
whichever of `SharedLanes::pool` and `SharedLanes::queues`, or any pool built over the same streams, it reads, so a frame
that waits for a retirement is released instead of waiting for a callback that never comes. A released frame finds its
retirement slot empty (`RetireSlot::status` is `None`: no callback stored a status) and must treat that as failed. A
`retire_into` continuation does so itself: its ticket carries `POISONED_STATUS`, and `confirm_retired` answers
`GpuError::DeclaredDead` (or `Poisoned(cause)` when a cause was recorded). A declaration on any pool over a device reaches every waiter on that device, also through another `CudaGpu` made over the
same `Device` object. A pool of several devices marks every one of them dead: to keep one device running, build one pool per device.

A pool of several backends is built by hand: `LanePoolBuilder::reserve` a range per backend, `Gpu::open_lanes_at` at the
range's first lane and `LanePoolBuilder::set` each stream's `queue()`. A lane refuses (`Err(Invalid)`) a marker of a
lane its own opening call did not make: a frame behind a marker of another backend waits for it with its own `Wait`
(`LanePool::reached`) before it submits. So lanes of two `open_lanes_at` calls on one device cannot order on the device:
open the lanes that must order each other in one call.

Every retirement that a callback ends because of a device fault, the faulting work's own included, is confirmed as
`Poisoned(cause)`, where `cause` is exactly `Gpu::poisoned()`. It is a `Fault` with `call` `"device work"`, the driver's `code` and its `name`. A status that is not a device fault (the work failed, the device is intact) is confirmed as `Call`. A retirement no callback ends (the caller declared the device dead and released the wait) is confirmed as `DeclaredDead`; see above.

`retire_into` is the same shape for a chain of frames: the stream travels inside the continuation instead of living in a
source, and the last frame hands it back to the source that stops it.

## Device attributes

`Gpu::attributes()` returns a `DeviceAttributes`: the multiprocessor count, the per-block shared-memory opt-in limit in
bytes, and the maximum resident threads per multiprocessor, plus `DeviceAttributes::max_resident_threads()` for the device-wide resident thread cap, which launch planners and
device-memory budgeters need. The query makes no driver call and cannot fail: opening the device fails with `Invalid`
naming an attribute that cannot be read. The fake reports
`fake::DEFAULT_ATTRIBUTES` until `FakeGpu::set_attributes` sets others; the fake module refuses a kernel opt-in above
its opt-in limit.

## Releasing and re-opening a device

A program can release a device completely and open it again in the same process, any number of times. After every holder
below is dropped, the driver's primary context is gone (`Driver::primary_context_active(ordinal)` reports `false`), the
process holds no memory on the card, and the next `CudaGpu::open` (or `Device::open`) makes a new context that works as the
first did.

**What holds the context.** The context is released when the last `Arc<Device>` goes. Holders, each directly or
through another:
- `CudaGpu`, and so everything that holds a `CudaGpu`: every `CudaStream` and shared `CudaQueue`
  (a lane), every module and kernel, every graph and so a `GraphCache`'s entries, the shared
  lane handles, and the retirement continuations of `retire_into`.
- `LanePool` and `SharedLanes`: a pool kept alive keeps the context.
- A work pool's frames that hold a lane pool, and a stage graph's frames that own a
  pool or a stream.
- `DeviceMemory`, `StreamPool`, `Vmm`, `PinnedHost`, `StreamCopier` and texture objects: they can outlive the gpu, and then they alone keep the context.
- A `Mover` (its copiers), and the completion tokens of work in flight, until the work retires.
- A call queued on a device's `DeferredCalls`. A `DeferredCalls` attached to
  a lattice is held by the lattice until it is completed.

Not holders: a `Block` (a plain address and size), a marker, and the loaded driver
and NVRTC.

**The order.** Drop outward in:

1. Complete the source (`LatticeSource::complete`).
2. Drop the lane pool and everything holding lanes: the streams and submitters, the `Mover`, and the work pool's frames
   (complete the pool that is attached to a lattice, then drop it). Dropping a stream
   waits for its device work.
3. Return the blocks: free device and pinned blocks to their backends, then drop the backends (`DeviceMemory`, `PinnedHost`, `StreamPool`, `Vmm`, `StreamCopier`).
4. Drop the kernels, modules, graphs and caches of graphs, and any deferral's queue: complete a `DeferredCalls` that is
   attached to a lattice, then drop it.
5. Drop the `CudaGpu` and every other `Arc<Device>`. The last drop releases the context, on the thread that drops it, and
   waits for the driver to tear it down.

**Out of order.** Nothing crashes; what is wrong is what stays.
- A holder that outlives the rest keeps the context until that holder drops.
- A stream dropped after the pool still waits for its own work, and a marker of a dropped pool is never reached.
- A pinned or device block not returned to its backend before the backend drops is not freed by the backend. A block's address is a plain number: using it after its backend and device are gone is
  the caller's error, which the crate cannot detect.

**When the context is never released.** One case keeps it for the life of the process; `Driver::primary_context_active`
reports `true` and a re-open gets the same context.
- A stream dropped after a sticky fault or a lost context, while retirements it armed are outstanding. The fault is sticky for the context, so
  the re-open meets the same fault; a program cannot recover in-process.

**What the fake shows and does not.** `FakeContext` counts retains and releases across opens. The fake has no "gpu dropped, pinned
host alive" except through `FakeContext::hold`, which stands for such a holder. Two opens of a `FakeContext` alive at once
get separate memory, where a second retain of a live primary context shares the first's.

## The fake device in residency and failure tests

`FakeGpu` can stand in for a card in tests of code that loads, holds and gives up device memory. These are fake-only controls and
records, beside `FakeGpu::alloc` and `free`:

- **Bytes.** `bytes_held()` and `peak_bytes()` count what was allocated and not freed, and the most held at once.
  `free_sized(addr, bytes)` frees an allocation only after checking that `addr` is live and its allocated size equals `bytes` (panicking on mismatch).
  `set_capacity(Some(n))` gives the device a size: `try_alloc` then fails with `Err(Call)` named `OUT_OF_MEMORY` when the
  allocation would hold more, and holds nothing. `free_bytes()` is the capacity less the bytes held. It is not `euhedral_memory`'s `Device::mem_info`: the fake counts the bytes
  asked for. The capacity belongs to the `FakeContext`, so a re-open keeps it; the bytes held and the injections belong to
  one open. The out-of-memory error has code 2: match on the code. `alloc` is
  `try_alloc` that panics.
- **Injected failures.** `fail_allocs(skip, count)` lets `skip` allocations through, then fails the next `count`;
  `fail_module_loads(skip, count)` does the same for `Module::from_source` and `from_image`, which then return
  `Err(Load)`. A call that fails changes nothing on the device.
- **Who called.** `calls()` is `log()` with a `FakeCaller` for each operation: the thread, its name, the CPU the
  submission ran on (where the platform tells) and a label. A frame that wants to be named wraps its work in
  `let _label = FakeGpu::label_caller("name")`. `memory_log()`
  lists each allocation and free in order with its caller.

The caller is the one who put the operation on its lane, not the thread that stepped the device.

## Features

| Feature | What it adds |
|---|---|
| `fake` | `FakeGpu`: a deterministic device for tests of code built on this crate; `FakeContext` is its context, with bytes held, a capacity, injected allocation and module-load failures and the caller of each operation (see "The fake device in residency and failure tests"). |
| `cuda` | The CUDA backend, on the driver and primary context `euhedral-memory` loads (`Driver::shared`): one library, one context. Linux and Windows. |

The traits and the fake compile on every platform the workspace builds on.

## Build and test

```sh
mise exec -- cargo test -p euhedral-gpu                      # traits and the fake backend: no device needed
mise exec -- cargo test -p euhedral-gpu --features cuda      # + the CUDA backend (its device tests pass without checking anything when there is no device)
CUDA_HOME=/path/to/toolkit mise exec -- cargo test -p euhedral-gpu --features cuda   # + kernels compiled from source
mise exec -- cargo run -p euhedral-gpu --features cuda --example graph_replay
```

NVRTC is found through `EUHEDRAL_NVRTC` (a library file) or `CUDA_HOME` (a toolkit); without it, tests that compile from
source skip and prebuilt images still load.
