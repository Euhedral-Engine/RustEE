# Device Lanes

[`LanePool`](../../../euhedral-graph/src/lanes.rs) names ordered hardware queues, and an ordered [`WorkPool`](../../../euhedral-graph/src/work_pool/pool.rs) over it turns their work into lattice sources.

## Device Timelines (`LanePool` and `Marker`)

A [`DeviceQueue`](../../../euhedral-graph/src/lanes.rs) is any ordered hardware or simulated timeline (a backend's stream, a copy engine, or [`FakeDevice`](../../../euhedral-graph/src/testing.rs)) whose progress is read without blocking (`completed()`).

- **`LanePool` and `LanePoolBuilder`:** A [`LanePool`](../../../euhedral-graph/src/lanes.rs) holds `1..=64` lanes. Single-backend callers open pools directly (for example the backend's `open_lanes` or `open_shared_lanes`). Multi-backend callers reserve `LaneId` ranges with [`LanePoolBuilder::reserve`](../../../euhedral-graph/src/lanes.rs), open each backend's queues at those IDs, fill them with `builder.set(...)`, and call `builder.build()`.
- **`Marker`:** A [`Marker`](../../../euhedral-graph/src/lanes.rs) names a point on one lane. `LanePool::reached(marker)` is `false` for a marker from another pool, and backend `await_marker` rejects it with `Invalid`.

## Lanes Under an Ordered `WorkPool`

For a device whose lanes submit through `&self` (a backend's `open_shared_lanes`), build a `WorkPool` with `WorkPoolSpec::with_ordered()` and one partition per lane. A frame submits to its lane's stream when it runs, offers its successor behind the marker the submission returned, and a frame that waits for a retirement holds its partition until the callback arrives or the device is declared dead. Nothing in RustEE offers a frame again: a frame that hears `Busy` hands itself back to its caller, which offers it again at the back of its partition, and order is promised only after submission. A front frame that is killed leaves its partition before its callback arrives, so a frame that holds memory the device still reads must carry no kill flag. Any thread offers; any worker runs.

- **Device health is the caller's.** RustEE adds no polling and no fault query. The caller's readiness closure (`WorkPoolSpec::with_readiness`, called once per request of a partition) asks the lanes' queues whether their work completed and, when the device failed, calls `LanePool::declare_dead`.
- **`DeviceHealth`:** the dead flag belongs to the device, not to a pool. A [`DeviceHealth`](../../../euhedral-graph/src/lanes.rs) handle is given by every queue of a device (`DeviceQueue::health`), so a declaration on any pool or query view over the device (a typed pool, its `as_queues` view, a pool built over the same queues) reaches every waiter on it. A frame whose wait the declaration releases finds its retirement slot empty and must treat that as failed (a `retire_into` continuation gets `POISONED_STATUS`, which `confirm_retired` reports as `GpuError::DeclaredDead`). A pool of several devices marks every device dead; build one pool per GPU to isolate one.
