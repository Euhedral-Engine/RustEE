# Device Lanes

[`LanePool`](../../../euhedral-graph/src/lanes.rs) names ordered hardware queues, and an ordered [`WorkPool`](../../../euhedral-graph/src/work_pool/pool.rs) over it turns their work into lattice sources.

## Device Timelines (`LanePool` and `Marker`)

A [`DeviceQueue`](../../../euhedral-graph/src/lanes.rs) is any ordered hardware or simulated timeline (a backend's stream, a copy engine, or [`FakeDevice`](../../../euhedral-graph/src/testing.rs)) whose progress is read without blocking (`completed()`).

- **`LanePool` and `LanePoolBuilder`:** A [`LanePool`](../../../euhedral-graph/src/lanes.rs) holds `1..=64` lanes. Single-backend callers open pools directly (for example the backend's `open_lanes` or `open_shared_lanes`). Multi-backend callers reserve `LaneId` ranges with [`LanePoolBuilder::reserve`](../../../euhedral-graph/src/lanes.rs), open each backend's queues at those IDs, fill them with `builder.set(...)`, and call `builder.build()`.
- **`Marker`:** A [`Marker`](../../../euhedral-graph/src/lanes.rs) names a point on one lane. `LanePool::reached(marker)` is `false` for a marker from another pool, and backend `await_marker` rejects it with `Invalid`.

## Lanes Under an Ordered `WorkPool`

For a device whose lanes submit through `&self` (a backend's `open_shared_lanes`), build a `WorkPool` with `WorkPoolSpec::with_ordered()` and one partition per lane. A frame submits to its lane's stream when it runs, offers its successor behind the marker the submission returned, and a frame that waits for a retirement holds its partition until the callback arrives or its failure domain is declared dead. Nothing in RustEE offers a frame again: a frame that hears `Busy` hands itself back to its caller, which offers it again at the back of its partition, and order is promised only after submission. A front frame that is killed leaves its partition before its callback arrives, so a frame that holds what its wait still guards must carry no kill flag. Any thread offers; any worker runs.

- **Health is the caller's.** RustEE adds no polling and no fault query. The caller's readiness closure (`WorkPoolSpec::with_readiness`, called once per request of a partition) asks the lanes' queues whether their work completed and, when the failure domain failed, calls `LanePool::declare_dead`.
- **One declaration reaches the device.** A declaration on any pool over a device (or on a view of it) reaches every waiter on that device. A frame whose wait the declaration releases finds its retirement slot empty and must treat that as failed. `LanePool::declare_dead` marks every device in its pool: to isolate one device's failure, build one pool per device.
