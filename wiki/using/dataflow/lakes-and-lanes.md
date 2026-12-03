# Lakes and Device Lanes

[`Lake`](../../../euhedral-graph/src/lake.rs) manages pools of ready lattice frames gated by active work units, while [`LanePool`](../../../euhedral-graph/src/lanes.rs) and [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) turn ordered hardware queues into lock-free lattice sources.

## `Lake` and `UnitGuard`

A [`Lake`](../../../euhedral-graph/src/lake.rs) wraps `N` single-partition [`QueueIngestSink`](../../../euhedral-core/src/ingest/queue.rs) instances behind the [`FrameSink`](../../../euhedral-core/src/generics/lattice.rs) trait. `lake.offer(frame)` hashes `frame.header().routing_hash()` to pick a sink, preserving per-hash order while spreading distinct hashes across sinks. Use separate lakes for distinct classes of work (for example, stage frames vs. host control work).

### Admission, Busy Periods, and Shutdown

A lake accepts frames **only** while at least one work unit is admitted:

1. **Admit before offering:** Call `let guard: UnitGuard = lake.admit()?;` before offering frames for a unit (a `StageGraph` does this itself: it admits one unit for each quantum it starts and drops it when the quantum retires). If admission is closed, `admit()` returns `Err(LakeClosed)`. Offering a frame when zero units are active or after closure returns `Err(frame)` untouched.
2. **Forking sub-units:** While a unit is running -- even after `complete_gracefully()` has closed new external admissions -- an existing `UnitGuard` can call `guard.fork()` to admit child work before dropping itself.
3. **Idle detach:** The first `admit()` of a busy period attaches the lake's sinks to the lattice. After `idle_release` elapses with zero active `UnitGuard`s, the lake emits a single key frame that detaches all sinks so idle lakes impose zero polling overhead on workers. Passing `Duration::ZERO` for `idle_release` keeps sinks attached for the lifetime of the lake.
4. **Graceful completion:** Drop every `UnitGuard` when its unit ends (a `StageGraph` does so for its quanta once they retire). Calling `lake.complete_gracefully()` closes external admission; once all live `UnitGuard`s drop, the sinks drain queued frames, complete, and detach.

## Device Timelines (`LanePool` and `Marker`)

A [`DeviceQueue`](../../../euhedral-graph/src/lanes.rs) represents any ordered hardware or simulated timeline (CUDA stream, Vulkan timeline semaphore queue, copy engine, or [`FakeDevice`](../../../euhedral-graph/src/testing.rs)) whose progress is queried via a single non-blocking atomic read (`completed()`).

- **`LanePool` and `LanePoolBuilder`:** A [`LanePool`](../../../euhedral-graph/src/lanes.rs) holds `1..=64` lanes. Single-backend callers open pools directly (for example `Gpu::open_lanes` or `open_shared_lanes`); multi-backend callers reserve contiguous `LaneId` ranges with [`LanePoolBuilder::reserve`](../../../euhedral-graph/src/lanes.rs), open each backend's queues at those IDs, populate them with `builder.set(...)`, and call `builder.build()`.
- **`Marker` identity:** Every [`Marker`](../../../euhedral-graph/src/lanes.rs) carries `(QueueId, LaneId, value)`. `LanePool::reached(marker)` returns `false` for markers from foreign pools, and backend `await_marker` calls reject foreign markers with `Invalid`.

## `LaneSource` and `LaneWork`

When a device submitter has single-owner `&mut` semantics (such as `euhedral_gpu::Stream`), wrap each lane in a [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) paired with [`LaneIntakes`](../../../euhedral-graph/src/lane_source/intake.rs) (or call `euhedral_gpu::open_lane_sources` directly).

### Delivery and Execution Contract

- **Non-blocking delivery:** Any thread calls `intakes.deliver(item, Deliver::Lane(id))` (per-lane FIFO MPSC intake) or `Deliver::Group(group_id)` (shared MPMC intake across a lane group, popped by whichever lane worker enters first). Delivery only enqueues and is safe from any thread; if the target lane completed or dropped, or the lane or group does not exist, `deliver` returns `Err(DeliveryRefused(item))` with `item` untouched so the caller can clean it up.
- **`request(demand)` and the lane's frame:** A `request` adds `demand` (dropped when another worker is inside), hands out ready frames within it and, when the lane has work, pushes a frame of its own to its receiver. That frame runs on a worker: it runs the retirements that arrived, checks hardware state once (`LaneState::check`), executes all ready [`LaneWork`](../../../euhedral-graph/src/lane_source/mod.rs) items (released waiting items -> per-lane intake -> group shared intake, with no artificial item budget) and hands out the frames the items made within that demand. A receiver must run the frames it is pushed.
- **`LaneWork::run` outcomes:**
  - `Outcome::Submitted { retire }`: the lane records a `Marker` (if needed), optionally arms a retirement when `retire == true`, and calls `then(marker, cx)` where the item delivers downstream work or queues output frames via `cx.ready(frame)`.
  - `Outcome::Finished`: host-side or no-op completion with no new marker; calls `then(None, cx)`.
  - `Outcome::Wait(w)`: hardware state is not ready; the item stays inside the source, blocking only later items that share the same `LaneWork::order()` key.
  - `Outcome::Failed(err)`: submission failed; invokes `failed(self, err, cx)` and delivers no successors.
- **`pull` never submits:** `LaneSource::pull` only hands over already-queued output frames; device submissions happen only in the lane's frame.
- **Drop order:** Dropping `LaneSource` quiesces in-flight device work first, closes lane state second, and drops the submitter last. When attached to a lattice, call `source.complete()` before dropping so intakes close and the lattice releases its handle. The drop waits for device work, so drop the source off the lattice's workers.
