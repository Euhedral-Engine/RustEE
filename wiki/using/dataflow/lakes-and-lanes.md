# Lakes and Device Lanes

[`Lake`](../../../euhedral-graph/src/lake.rs) admits frames while work units are active, while [`LanePool`](../../../euhedral-graph/src/lanes.rs) and [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) turn ordered hardware queues into lattice sources.

## `Lake` and `UnitGuard`

A [`Lake`](../../../euhedral-graph/src/lake.rs) is a [`FrameSink`](../../../euhedral-core/src/generics/lattice.rs) that accepts frames only while work units are admitted. Frames with the same routing hash keep their order. Use separate lakes for distinct classes of work (for example, stage frames vs. host control work).

### Admission and Shutdown

1. **Admit before offering.** Call `let guard: UnitGuard = lake.admit()?;` before offering frames for a unit (a `StageGraph` does this for each quantum it starts). `admit()` returns `Err(LakeClosed)` once admission is closed. Offering a frame when no unit is active, or after closure, returns `Err(frame)` untouched.
2. **Forking.** A running unit may call `guard.fork()` to admit child work, even after `complete_gracefully()` has closed external admission.
3. **Idle release.** After `idle_release` passes with no active `UnitGuard`, the lake detaches from the lattice until the next `admit()`. `Duration::ZERO` keeps it attached for its lifetime.
4. **Graceful completion.** Drop every `UnitGuard` when its unit ends. `lake.complete_gracefully()` closes external admission. Once all guards drop, the lake drains queued frames and detaches.

## Device Timelines (`LanePool` and `Marker`)

A [`DeviceQueue`](../../../euhedral-graph/src/lanes.rs) is any ordered hardware or simulated timeline (CUDA stream, copy engine, or [`FakeDevice`](../../../euhedral-graph/src/testing.rs)) whose progress is read without blocking (`completed()`).

- **`LanePool` and `LanePoolBuilder`:** A [`LanePool`](../../../euhedral-graph/src/lanes.rs) holds `1..=64` lanes. Single-backend callers open pools directly (for example `Gpu::open_lanes` or `open_shared_lanes`). Multi-backend callers reserve `LaneId` ranges with [`LanePoolBuilder::reserve`](../../../euhedral-graph/src/lanes.rs), open each backend's queues at those IDs, fill them with `builder.set(...)`, and call `builder.build()`.
- **`Marker`:** A [`Marker`](../../../euhedral-graph/src/lanes.rs) names a point on one lane. `LanePool::reached(marker)` is `false` for a marker from another pool, and backend `await_marker` rejects it with `Invalid`.

## `LaneSource` and `LaneWork`

For a device submitter that needs `&mut` (such as `euhedral_gpu::Stream`), wrap each lane in a [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) paired with [`LaneIntakes`](../../../euhedral-graph/src/lane_source/intake.rs), or call `euhedral_gpu::open_lane_sources`.

### Delivery and Execution Contract

- **Delivery:** `intakes.deliver(item, Deliver::Lane(id))` (FIFO per lane) or `Deliver::Group(group_id)` (whichever lane of the group is free) is safe from any thread and only enqueues. If the lane or group is gone or finished, `deliver` returns `Err(DeliveryRefused(item))` with `item` untouched.
- **`LaneWork::run` outcomes:**
  - `Outcome::Submitted { retire }`: the lane records a `Marker` and calls `then(marker, cx)`, which delivers downstream work or queues output frames with `cx.ready(frame)`. `retire == true` also arms a retirement.
  - `Outcome::Finished`: host-side completion with no marker; calls `then(None, cx)`.
  - `Outcome::Wait(w)`: the hardware is not ready. The item waits and holds back only later items with the same `LaneWork::order()` key.
  - `Outcome::Failed(err)`: submission failed; calls `failed(self, err, cx)` and delivers no successors.
- **Drop order:** When attached to a lattice, call `source.complete()` before dropping the source. Dropping waits for in-flight device work, so drop it off the lattice's workers.
