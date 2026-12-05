# Device Lanes

[`LanePool`](../../../euhedral-graph/src/lanes.rs) names ordered hardware queues, and an ordered [`WorkPool`](../../../euhedral-graph/src/work_pool/pool.rs) over it turns their work into lattice sources. [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) is the older shape, for a submitter that needs `&mut`.

## Device Timelines (`LanePool` and `Marker`)

A [`DeviceQueue`](../../../euhedral-graph/src/lanes.rs) is any ordered hardware or simulated timeline (a backend's stream, a copy engine, or [`FakeDevice`](../../../euhedral-graph/src/testing.rs)) whose progress is read without blocking (`completed()`).

- **`LanePool` and `LanePoolBuilder`:** A [`LanePool`](../../../euhedral-graph/src/lanes.rs) holds `1..=64` lanes. Single-backend callers open pools directly (for example the backend's `open_lanes` or `open_shared_lanes`). Multi-backend callers reserve `LaneId` ranges with [`LanePoolBuilder::reserve`](../../../euhedral-graph/src/lanes.rs), open each backend's queues at those IDs, fill them with `builder.set(...)`, and call `builder.build()`.
- **`Marker`:** A [`Marker`](../../../euhedral-graph/src/lanes.rs) names a point on one lane. `LanePool::reached(marker)` is `false` for a marker from another pool, and backend `await_marker` rejects it with `Invalid`.

## Lanes Under an Ordered `WorkPool`

For a device whose lanes submit through `&self` (a backend's `open_shared_lanes`), build a `WorkPool` with `WorkPoolSpec::with_ordered()` and one partition per lane. A frame submits to its lane's stream when it runs, offers its successor behind the marker the submission returned, and a frame that waits for a retirement holds its partition until the callback arrives or its failure domain is declared dead. Nothing in RustEE offers a frame again: a frame that hears `Busy` hands itself back to its caller, which offers it again at the back of its partition, and order is promised only after submission. A front frame that is killed leaves its partition before its callback arrives, so a frame that holds what its wait still guards must carry no kill flag. Any thread offers; any worker runs.

- **Health is the caller's.** RustEE adds no polling and no fault query. The caller's readiness closure (`WorkPoolSpec::with_readiness`, called once per request of a partition) asks the lanes' queues whether their work completed and, when the failure domain failed, calls `LanePool::declare_dead`.
- **`FailureDomain`:** the dead flag belongs to a failure domain, not to a pool. A [`FailureDomain`](../../../euhedral-graph/src/lanes.rs) handle is given by every queue of one failure domain (`DeviceQueue::failure_domain`), so a declaration on any pool or query view over it (a typed pool, its `as_queues` view, a pool built over the same queues) reaches every waiter on its timelines. A frame whose wait the declaration releases finds its retirement slot empty and must treat that as failed. A pool over several failure domains marks every one of them dead; build one pool per failure domain to isolate one (a GPU's backend gives one per device).

## `LaneSource` and `LaneWork`

For a device submitter that needs `&mut` (such as a backend's stream type), wrap each lane in a [`LaneSource`](../../../euhedral-graph/src/lane_source/source.rs) paired with [`LaneIntakes`](../../../euhedral-graph/src/lane_source/intake.rs).

### Delivery and Execution Contract

- **Delivery:** `intakes.deliver(item, Deliver::Lane(id))` (FIFO per lane) or `Deliver::Group(group_id)` (whichever lane of the group is free) is safe from any thread and only enqueues. If the lane or group is gone or finished, `deliver` returns `Err(DeliveryRefused(item))` with `item` untouched.
- **`LaneWork::run` outcomes:**
  - `Outcome::Submitted { retire }`: the lane records a `Marker` and calls `then(marker, cx)`, which delivers downstream work or queues output frames with `cx.ready(frame)`. `retire == true` also arms a retirement.
  - `Outcome::Finished`: host-side completion with no marker; calls `then(None, cx)`.
  - `Outcome::Wait(w)`: the hardware is not ready. The item waits and holds back only later items with the same `LaneWork::order()` key.
  - `Outcome::Failed(err)`: submission failed; calls `failed(self, err, cx)` and delivers no successors.
- **Drop order:** When attached to a lattice, call `source.complete()` before dropping the source. Dropping waits for in-flight device work, so drop it off the lattice's workers.
