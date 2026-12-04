# Device Lanes

[`LanePool`](../../../euhedral-graph/src/lanes.rs) and [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) turn ordered hardware queues into lattice sources.

## Device Timelines (`LanePool` and `Marker`)

A [`DeviceQueue`](../../../euhedral-graph/src/lanes.rs) is any ordered hardware or simulated timeline (a backend's stream, a copy engine, or [`FakeDevice`](../../../euhedral-graph/src/testing.rs)) whose progress is read without blocking (`completed()`).

- **`LanePool` and `LanePoolBuilder`:** A [`LanePool`](../../../euhedral-graph/src/lanes.rs) holds `1..=64` lanes. Single-backend callers open pools directly (for example the backend's `open_lanes` or `open_shared_lanes`). Multi-backend callers reserve `LaneId` ranges with [`LanePoolBuilder::reserve`](../../../euhedral-graph/src/lanes.rs), open each backend's queues at those IDs, fill them with `builder.set(...)`, and call `builder.build()`.
- **`Marker`:** A [`Marker`](../../../euhedral-graph/src/lanes.rs) names a point on one lane. `LanePool::reached(marker)` is `false` for a marker from another pool, and backend `await_marker` rejects it with `Invalid`.

## `LaneSource` and `LaneWork`

For a device submitter that needs `&mut` (such as a backend's stream type), wrap each lane in a [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) paired with [`LaneIntakes`](../../../euhedral-graph/src/lane_source/intake.rs), or call a backend's `open_lane_sources`.

### Delivery and Execution Contract

- **Delivery:** `intakes.deliver(item, Deliver::Lane(id))` (FIFO per lane) or `Deliver::Group(group_id)` (whichever lane of the group is free) is safe from any thread and only enqueues. If the lane or group is gone or finished, `deliver` returns `Err(DeliveryRefused(item))` with `item` untouched.
- **`LaneWork::run` outcomes:**
  - `Outcome::Submitted { retire }`: the lane records a `Marker` and calls `then(marker, cx)`, which delivers downstream work or queues output frames with `cx.ready(frame)`. `retire == true` also arms a retirement.
  - `Outcome::Finished`: host-side completion with no marker; calls `then(None, cx)`.
  - `Outcome::Wait(w)`: the hardware is not ready. The item waits and holds back only later items with the same `LaneWork::order()` key.
  - `Outcome::Failed(err)`: submission failed; calls `failed(self, err, cx)` and delivers no successors.
- **Drop order:** When attached to a lattice, call `source.complete()` before dropping the source. Dropping waits for in-flight device work, so drop it off the lattice's workers.
