# Device Lanes & `LaneSource`

[`euhedral-graph::lanes`](../../../../euhedral-graph/src/lanes.rs) and [`euhedral-graph::lane_source`](../../../../euhedral-graph/src/lane_source/mod.rs) define the backend-neutral device timeline traits (`DeviceQueue`, `LaneControl`, `LaneSubmit`) and the per-lane `LatticeSource` (`LaneSource`) that drives single-owner device streams without locks or worker waits.

## `DeviceQueue`, `Marker`, `LanePool`, and `LaneControl` (`src/lanes.rs`)

- **`QueueId` and `Marker`:** Every `DeviceQueue` has a process-unique opaque `QueueId` (allocated from a monotonic atomic counter). A `Marker` (`Copy`) carries `(QueueId, LaneId, u64)`: `LanePool::reached(marker)` calls `queue.completed() >= marker.value()` (one non-blocking atomic read) **only** if `queue.id() == marker.queue_id()`, returning `false` for markers from any other pool or previous device open, and backend `await_marker` calls reject foreign `QueueId`s with `Err(Invalid)`.
- **`LanePool<L>` (`1..=64` lanes) & `LanePoolBuilder`:**
  - Composed across one or more backends by calling `builder.reserve(count)` to claim contiguous `LaneId`s, opening backend queues at those IDs, calling `builder.set(first, queue)`, and finalizing an immutable `Arc<LanePool<L>>`.
  - Default `L = dyn DeviceQueue` exposes only the read-only `completed()` side. Typed pools (`LanePool<MyQueue>` for a backend's own queue type) let `StageGraph` stages borrow `&L` directly via `StageCx::lane_handle()` and expose a query view via `LanePool::as_queues()` for the lane intakes (keep the `Arc<LanePool<dyn DeviceQueue>>` returned by `as_queues()` alive for the full lifetime of the typed pool!).
- **Placement & reserved lanes (`StageGraphSpec`):**
  - `set_reserved_lanes` sets aside dedicated lanes; `StageGraph::new` refuses a lane the pool lacks or a list that reserves every lane (`GraphError::Lanes`).
  - The `hash` given to `StageGraph::start` picks the quantum's root/home lane among the non-reserved lanes, so quanta started with one hash share a stream and a quantum's critical path stays on one stream.
  - Stages that do not continue a predecessor's lane select an allowed lane via `Placement::Random` (thread-local PRNG, zero shared atomic contention) or `Placement::Fixed(fn)` (deterministic mapping that also overrides predecessor lane continuation).
- **`LaneControl` & `RetireSlot`:** Shared lanes used by `StageGraph` implement `LaneControl`:
  - `await_marker(marker)`: enqueues a device-side wait behind `marker` without blocking the host.
  - `notify_retired(&Arc<RetireSlot>)`: registers a host callback storing the backend's completion status (`0` on success, non-zero error code on fault) in the `RetireSlot`, settled via `confirm_retired(status)`. A stage graph's frame waiting on the slot sits in the work pool's heap and is released once the slot arrived or the pool was declared dead (`LanePool::declare_dead`, called from the check set with `StageGraphSpec::set_health_check`). Because each caller supplies its own `Arc<RetireSlot>`, independent quanta sharing one lane never mix retirement statuses. `RetireSlot` is thread safe.

---

## `LaneSource`, `LaneIntakes`, and `LaneWork` (`src/lane_source/`)

When a backend stream uses the single-owner submitter model (`Stream: Send + !Sync`), a [`LaneSource<S, T, W>`](../../../../euhedral-graph/src/lane_source/source.rs) owns both the submitter `S: LaneSubmit` and custom per-lane state `T: LaneState` inside a `SourceCell`, turning the stream into an ordinary `LatticeSource`.

### Intake Queues (`LaneIntakes` & `GroupId`)

Any thread calls `LaneIntakes::deliver(work, target)`, which **only enqueues** and returns `Err(DeliveryRefused(work))` with the work untouched if the target lane or group has completed or dropped, or does not exist:
- `Deliver::Lane(LaneId)`: pushes onto that lane's private `MpscQueue`, preserving strict per-lane delivery order.
- `Deliver::Group(GroupId)`: pushes onto a `GroupId`'s shared `MpmcQueue`, allowing whichever `LaneSource` in the group a worker visits first to pop and run the item (a group may span multiple backends, and each lane belongs to at most one group).

### `LaneSource::request(demand)` and the Lane's Frame

`request` runs no item: a worker that enters adds `demand` to the lane's plain demand (one that cannot enter drops it), hands out ready output frames, and pushes the lane's own frame when an intake has work or retirements are outstanding. That frame runs steps 2 to 5 on a worker:

1. **Add `demand`** (in `request`).
2. **Drain arrived retirements** (`submitter.poll_retired`) in order and invoke their `LaneWork::retired` callbacks.
3. **Sample hardware state once** (`LaneState::check(&mut state, &mut submitter)`).
4. **Execute all ready `LaneWork` items with no artificial batch budget** (a long submission runs on the visiting worker while other workers serve other lanes), strictly in priority order:
   1. Previously held `Outcome::Wait` items whose `LaneState::met` predicate is now satisfied,
   2. The lane's private MPSC intake,
   3. The lane group's shared MPMC intake.
   For each item:
   - Cross-lane `item.waits()` markers belonging to the stream's pool are awaited on the device via `submitter.await_marker`; markers from foreign pools are passed to the item via `LaneCx::bridges()` instead of failing.
   - `item.run(&mut cx)` returns:
     - `Outcome::Submitted { retire }`: `LaneSource` records a `Marker` (if the marker ring returns `Ok(None)` because all marker slots are busy, the lane stalls cleanly and retries marking on the next visit without re-running `item.run`!), optionally arms retirement, and calls `item.then(marker, &mut cx)` to deliver successor items and queue output `FrameBox`es.
     - `Outcome::Finished`: calls `item.then(None, &mut cx)` with no device marker.
     - `Outcome::Wait(cond)`: retains the item inside `SourceCell`; any subsequent items carrying the same `LaneWork::order(&self) -> Option<OrderKey>` queue behind it so per-key order is preserved across hardware waits.
     - `Outcome::Failed(err)`: invokes `item.failed(err, &mut cx)` and delivers no successors (`failed` also runs if ordering, marking, or arming retirement fails).
5. **Push ready output frames** up to the demand left, if the frame can enter the output side.

`LaneSource::pull` drains already-queued output frames up to `demand` (honoring `stop`) and **never** submits device work, pushes the lane's frame or touches the requested demand.

### Mandatory `LaneSource` Drop Order

When `LaneSource` drops (in the owning component's cold stop path, off the lattice's workers), field teardown runs in strict three-step order:
1. `submitter.quiesce()` waits for in-flight device work and callbacks on that stream to finish.
2. Per-lane `state` (`T: LaneState`) and queued items close/drop while the device resources they reference are idle.
3. `submitter` drops last, destroying the underlying backend stream.
