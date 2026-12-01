# euhedral-gpu glossary

The implementation-level terms of [`euhedral-gpu`](README.md): how a recording is identified and captured,
and the rings and caches under a stream. The terms a user submits work with (streams, markers, retirement,
modules, sequences, graphs) and the lifecycle are in the [top-level glossary](../GLOSSARY.md). Paths are
relative to this crate. Entries run from the lowest layer up: streams, recording, caches.

**device attributes** ([`DeviceAttributes`](src/api.rs), `Gpu::attributes`): the limits of an open device that a launch planner
sizes work by: its multiprocessor count and its per-block shared-memory opt-in limit in bytes. Read once when a CUDA device
opens; settable on the fake (`FakeGpu::set_attributes`).

**marker ring** ([`StreamOptions::markers`](src/api.rs), [`ring`](src/ring.rs)): each CUDA stream has a ring of events for its
markers (256 by default), made by any number of threads. A number is claimed by compare-and-set once the slot's previous
marker completed (`mark()` returns `Err(Busy)` rather than reuse a slot whose marker has not completed), the claimant records
the event and stores the number's entry, and a scan finds markers complete in order, stopping at a number whose entry is not
stored yet; a claimant that cannot record stores a skipped number. An await on a marker that already completed adds no device
wait. An await that races a claimant re-recording a slot is made safe without a lock: the awaiter raises a per-slot pin before
it enqueues its wait, and a claimant that finds the slot pinned waits out the pin (one driver call) or gives its number up.

**shared lane** ([`Lane`](src/api.rs), [`cuda::CudaQueue`](src/cuda/stream.rs)): the shared side of a stream that any worker
submits to through `&self`: `submit`, `submit_marked` (the marker is claimed before the work, so a refusal comes before it) and
`mark`, and the graph-facing `LaneControl` (`await_marker`, `notify_retired`, `confirm_retired`). It has no retirement channel
and keeps no values: each retirement names the `RetireCell` its callback fills, and a stage's held values are released by its
`retired` hook. `Stream::shared()` is the handle; `open_shared_lanes` opens a device's lanes as a `LanePool` typed over it.
The driver stream is destroyed, after its work, with the last handle.

**retirement queue** ([`retire`](src/retire.rs), [`cuda::retire`](src/cuda/retire.rs)): each stream owns
one unbounded lock-free MPSC queue. Under the retirement device-error contract, every armed retirement (both owned
stream retirements queued here and shared-lane `RetireCell` retirements) delivers **exactly one** callback or
completion carrying `0` on success or the non-zero device error status on a stream or context fault rather than hanging
unanswered (both CUDA and `fake` uphold this). The CUDA backend deliberately uses `cuStreamAddCallback` rather than
`cuLaunchHostFunc`: `cuLaunchHostFunc` carries no `CUresult` status and is not called when a CUDA context enters an
error state, so replacing `cuStreamAddCallback` with `cuLaunchHostFunc` without an explicit fault-sweep mechanism that
answers every armed retirement on context error would violate the contract and hang callers. The callback only pushes
that status onto the queue (or stores it in the armed `RetireCell`): no driver call, no lock, no free, and no
allocation while fewer than `UNPOLLED_RETIREMENTS` (252) statuses wait unpolled. A retirement's number is not sent: a
stream's callbacks run in the order they were enqueued, so the n-th status that arrives belongs to the n-th retirement
armed. `poll_retired` drains the queue and dispatches. If the device is poisoned, it reports the retirements still
outstanding with `POISONED_STATUS`; a status that arrives with no retirement armed poisons the device with `Invalid`.

**kept values** ([`Enqueue::keep`](src/api.rs), [`kept`](src/kept.rs)): values a submitter holds until a
retirement is confirmed, so the host buffers a copy reads stay live. The submitter owns them in a
`PlainQueue`, so releasing them needs no lock. The values a recording keeps are frozen into an immutable
`Arc<[..]>` that the recording's own run, its graph and every replay share.

**programmatic launch** (`Launch::programmatic`): a programmatic dependent launch. The kernel may start before the
previous kernel on its stream has finished and must wait for it itself (`griddepcontrol.wait`). The CUDA backend
launches it with `cuLaunchKernelEx` and the programmatic-stream-serialization attribute; a recording captures it as a
programmatic edge. A driver without `cuLaunchKernelEx` refuses it (`GpuError::Invalid`) and still makes every other
launch. Compute capability 9.0 or newer.

**kernel options** (`KernelOptions`, `Module::kernel_with`): what a kernel is opted in to when it is looked up. Today the
most dynamic shared memory a launch may ask for; CUDA sets it once with `cuFuncSetAttribute`. The limit is per kernel of
the module, shared by its handles, and a repeated lookup only raises it. A launch above it is `GpuError::Invalid`.

**kernel occupancy** (`Kernel::occupancy`): the maximum number of active blocks of `(block_threads, dynamic_shared_bytes)`
that can reside concurrently on one multiprocessor. CUDA calls `cuOccupancyMaxActiveBlocksPerMultiprocessor` (entering the
device context; intended for setup or planning time rather than the hot submission path). Returns `Ok(0)` when a block
configuration cannot reside on a multiprocessor (including oversized `block_threads` or dynamic shared memory above the
kernel's opted-in limit) and `Err(GpuError::Invalid(_))` for `0` or `> i32::MAX` threads. The fake models it
deterministically from `DeviceAttributes` and the kernel's dynamic shared limit, or uses a per-kernel override set with
`FakeGpu::set_kernel_occupancy`.

**shape and fingerprint** ([`ShapeHasher`, `Fingerprint`](src/shape.rs)): the shape of a sequence is its
operations in order with their streams, order edges, kernels, geometry, programmatic flag, argument layouts and copy
parameters; the fingerprint is 128 bits of it. A changed shape is `GpuError::ShapeChanged`.

**shadow stream** ([`CudaSequence`](src/cuda/graph.rs)): the stream a recording captures a stream's work
on, so the real stream is never in capture mode and a failed capture never disturbs the work.

**shared graph cache, instance, graph hold** ([`SharedGraphCache`](src/graph_cache.rs), [`instances`](src/instances.rs), [`GraphHold`](src/hold.rs)): the graph cache of shared lanes. A recorded graph is used by one thread at a time, so a key that several workers run at once has several instances, in a fixed set-associative table of slots partitioned into balanced sets of at most 8 slots (one set covering the full capacity when `capacity <= 8`, giving exact global LRU) whose one atomic word says empty, free or busy: a worker takes a free instance of its key from its home set by one compare-and-set, and one that finds none records an instance of its own in that set (it never waits). Lookup, reservation, eviction, `contains`, and `len` all run in `O(1)` time independent of capacity. The instance goes back once the replay is enqueued; the recording's host buffers go to the caller's `GraphHold`, which the stage drops in `Stage::retired`, after the device work ended. Capacity counts instances, and a full set evicts its least recently used free instance; a key is recorded on its second sighting. A key whose recordings fail `MAX_FAILED_RECORDINGS` times in a row, or whose body asks for a library stream, is marked unrecordable in a fixed lock-free table whose cleared and expired slots are reused; entries age out after `failed_age_out_uses` completed uses of the cache (`DEFAULT_FAILED_AGE_OUT_USES` by default, configured via `SharedGraphCache::with_capacity_and_age_out`), counted in `GraphStats::aged_out_unrecordable`, so an unrecordable key receives a fresh set of recording attempts once aged out. `set_replay_as_recorded` (off by default) makes a hit replay the instance as it is, with no pass of the body: the caller promises the key covers every argument and shape and that the body does nothing outside its enqueues; debug builds still run a comparing pass and panic on a violation they can see.

**private stream, fork** ([`cuda::stream`](src/cuda/stream.rs), [`handles`](src/handles.rs)): a replay on a shared CUDA lane never launches on the lane: with several threads submitting to one stream a `cuGraphLaunch` can overtake the `cuStreamWaitEvent` its own thread issued just before it (driver 615.71.09, CUDA 13.4). The worker takes a stream of its own from the lane's lock-free stock, forks it from the lane (an event recorded on the lane, awaited by the private stream), makes the cross-lane waits and the launch there, and joins the lane back (an event recorded on the private stream, awaited by the lane); the marker follows the join. The same streams are the shadow streams a recording captures on.

**graph cache** ([`GraphCache`](src/graph_cache.rs)): a lane's recorded graphs by key (`Copy + Eq + Hash`), backed by a preallocated `HashMap`, `Slab`, and intrusive `ListHead`. A hit looks up in `O(1)` time, runs the body as an update pass, and replays the graph; a miss runs the body for real once and records it; a body whose shape no longer matches is run for real and recorded again, in place when the driver can. `warm` records a missing key and leaves a recorded one alone. The cache holds at most `capacity` graphs (128 by default): at the bound the oldest goes to the stale list in `O(1)` time, `retain` removes rejected entries in a single `O(n)` pass, and `free_stale` frees them. After the first record of a key, a hit allocates nothing.

**span** ([`Span`](src/spans.rs)): a timed span of one stream's work. A stream keeps `StreamOptions::spans` of them (16 by default, two timing events each) with free slots tracked in an `IndexPool` for `O(1)` `span_begin` and release; `span_begin` is `Err(Busy)` when all slots are open or unread, and a stream opened with 0 refuses them.

**texture object** ([`cuda::texture`](src/cuda/texture.rs)): `TexObject` over pitched device memory,
described by a `View` (filter, address and coordinate modes). The object does not own the memory. A view
whose base or pitch misses the device's alignment, or whose pitch is less than a row, is an `Err` before
the driver is asked.

**tensor map** ([`tensor_map`](src/tensor_map.rs)): `TensorMap`, the driver-encoded descriptor of a global tensor (`CUtensorMap`,
128 bytes aligned to 64) that a kernel takes by value to move tiles with the Tensor Memory Accelerator. A `TiledMap`
describes the tensor and the box one copy moves; `TensorMap::tiled` encodes it (a prepare's driver call), after
`TiledMap::check` refuses an invalid description. The map does not own the memory.
