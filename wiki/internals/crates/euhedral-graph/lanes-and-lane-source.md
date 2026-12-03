# Device Lanes & `LaneSource`

[`euhedral-graph::lanes`](../../../../euhedral-graph/src/lanes.rs) and [`euhedral-graph::lane_source`](../../../../euhedral-graph/src/lane_source/mod.rs) define the backend-neutral device timeline traits (`DeviceQueue`, `LaneControl`, `LaneSubmit`) and the per-lane `LatticeSource` (`LaneSource`) that drives single-owner device streams without locks or worker waits.

## `DeviceQueue`, `Marker`, `LanePool`, and `LaneControl` (`src/lanes.rs`)

- **`QueueId` and `Marker`:** Every `DeviceQueue` has a process-unique opaque `QueueId` (allocated from a monotonic atomic counter). A `Marker` (`Copy`) carries `(QueueId, LaneId, u64)`: `LanePool::reached(marker)` calls `queue.completed() >= marker.value()` (one non-blocking atomic read) **only** if `queue.id() == marker.queue_id()`, returning `false` for markers from any other pool or previous device open, and backend `await_marker` calls reject foreign `QueueId`s with `Err(Invalid)`.
- **`LanePool<L>` (`1..=64` lanes) & `LanePoolBuilder`:**
  - Composed across one or more backends by calling `builder.reserve(count)` to claim contiguous `LaneId`s, opening backend queues at those IDs, calling `builder.set(first, queue)`, and finalizing an immutable `Arc<LanePool<L>>`.
  - Default `L = dyn DeviceQueue` exposes only the read-only `completed()` side. Typed pools (`LanePool<CudaQueue>`, `LanePool<FakeQueue>`) let `StageGraph` stages borrow `&L` directly via `StageCx::lane_handle()` and expose a query view via `LanePool::as_queues()` for `Completions::new` (keep the `Arc<LanePool<dyn DeviceQueue>>` returned by `as_queues()` alive for the full lifetime of the typed pool!).
- **Placement & `next_home`:**
  - `LanePool::with_reserved_lanes` sets aside dedicated lanes excluded from default compute rotation.
  - `next_home()` rotates round-robin over non-reserved compute lanes to assign each `StageGraph` quantum's root/home lane, keeping a quantum's critical path on a single stream without cross-stream synchronization.
  - Stages that do not continue a predecessor's lane select an allowed lane via `Placement::Random` (thread-local PRNG, zero shared atomic contention) or `Placement::Fixed(fn)` (deterministic mapping that also overrides predecessor lane continuation).
- **`LaneControl` & `RetireCell`:** Shared lanes used by `StageGraph` implement `LaneControl`:
  - `await_marker(marker)`: enqueues a device-side wait behind `marker` without blocking the host.
  - `notify_retired(&Arc<RetireCell>)`: registers a host callback storing the backend's completion status (`0` on success, non-zero error code on fault) into `RetireCell`'s single atomic word, polled by `Completions::after_retired` and settled via `confirm_retired(status)`. Because each caller supplies its own `Arc<RetireCell>`, independent quanta sharing one lane never contend or mix retirement statuses.

---

## `LaneSource`, `LaneIntakes`, and `LaneWork` (`src/lane_source/`)

When a backend stream uses the single-owner submitter model (`Stream: Send + !Sync`), a [`LaneSource<S, T, W>`](../../../../euhedral-graph/src/lane_source/source.rs) owns both the submitter `S: LaneSubmit` and custom per-lane state `T: LaneState` inside a `SourceCell`, turning the stream into an ordinary `LatticeSource`.

### Intake Queues (`LaneIntakes` & `GroupId`)

Any thread calls `LaneIntakes::deliver(work, target)`, which **only enqueues** and returns `Err(DeliveryRefused { reason, refused })` with the work untouched if the target lane or group has completed or dropped (`Closed`), or the lane or group does not exist (`UnknownLane`, `UnknownGroup`):
- `Deliver::Lane(LaneId)`: pushes onto that lane's private `MpscQueue`, preserving strict per-lane delivery order.
- `Deliver::Group(GroupId)`: pushes onto a `GroupId`'s shared `MpmcQueue`, allowing whichever `LaneSource` in the group a worker visits first to pop and run the item (a group may span multiple backends, and each lane belongs to at most one group).

### `request`, the Key Frame, and its Pass

A `LaneSource` owns one **key frame** (a `KeySlot` and `KeyPacing`, as `Completions` does for its poll frame). Everything the lane keeps belongs to the key's pass, so a worker runs the heavy work as an ordinary frame and the executor times it. Two `SourceCell`s split the source: `work` (submitter, state, waiting, armed and unmarked items, the ready queue's producer) is entered only by the key, and `out` (the ready queue's consumer and the dead-letter handle) by `request`, `pull` and the key's tail. A single-producer single-consumer queue joins them, so a `request` or `pull` hands out ready frames while the key runs a long item.

**`request(demand)`** (the lattice serializes nothing here; any worker may call it):
1. Banks `demand` (a `Release` `fetch_add`, saturating at `u64::MAX`, which is never decremented on spend) and sets a wake flag.
2. Hands out ready frames within the banked demand if `out` is free; otherwise leaves the wake flag for whoever holds it.
3. Pushes the key when it is due and home: work waiting in an intake of a lane that is not stalled; or the lane holds armed, waiting or unmarked items and either the pacing window is over or the backend's retirement event count (`LaneSubmit::retirement_events`) moved since the last poll began. An empty pass opens a window (16 us, doubled per further empty pass up to 100 us); a pass that moved anything (an item ran, a retirement arrived, a mark went through) does not. A key that is away, a completed source and a source with no receiver push nothing.

**The key's pass** (`execute` of the key frame; a drop guard runs the tail also when an item panics):
1. Drains arrived retirements (`submitter.poll_retired`) in order and invokes their `LaneWork::retired`.
2. Samples hardware state once (`LaneState::check`).
3. Retries the unmarked item's mark, then executes all ready `LaneWork` items with no artificial budget, in priority order: held `Outcome::Wait` items whose `met` is now true, the lane's private MPSC intake, the group's shared MPMC intake. Per item:
   - Cross-lane `item.waits()` markers belonging to the stream's pool are awaited on the device via `submitter.await_marker`; markers from foreign pools are passed to the item via `LaneCx::bridges()`.
   - `item.run(&mut cx)` returns:
     - `Outcome::Submitted { retire }`: the lane records a `Marker` (if the marker ring returns `Ok(None)`, the lane stalls and retries the mark in the next pass without re-running `item.run`), optionally arms a retirement, and calls `item.then(marker, &mut cx)` to deliver successors and queue output frames.
     - `Outcome::Finished`: `item.then(None, &mut cx)`.
     - `Outcome::Wait(cond)`: the item stays in the source; later items with the same `LaneWork::order()` key queue behind it.
     - `Outcome::Failed(err)`: `item.failed(err, &mut cx)`, no successors (`failed` also runs if ordering, marking or arming fails).
4. The tail publishes what the lane holds (`held`, `stalled`, the ready depth), releases `work`, updates the pacing (`found` if anything moved, else an empty window), and serves the requests that arrived meanwhile within the banked demand.

`LaneSource::pull` takes already-queued output frames up to `demand` (honoring `stop`) and **never** submits device work, pushes the key or touches banked demand. A `request` made while the key is away pushes nothing: the key's tail serves it. `complete` while the key is out runs no pass afterwards.

### Mandatory `LaneSource` Drop Order

When `LaneSource` drops (complete it and drop it in the owning component's cold stop path, off the lattice's workers: if the key held the last reference, the drop runs on the worker that ran the key), field teardown runs in strict three-step order:
1. `submitter.quiesce()` waits for in-flight device work and callbacks on that stream to finish.
2. Per-lane `state` (`T: LaneState`) and queued items close/drop while the device resources they reference are idle.
3. `submitter` drops last, destroying the underlying backend stream.
