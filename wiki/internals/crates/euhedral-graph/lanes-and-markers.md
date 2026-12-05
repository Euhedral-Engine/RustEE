# Device Lanes & Markers

[`euhedral-graph::lanes`](../../../../euhedral-graph/src/lanes.rs) defines the backend-neutral device timeline traits (`DeviceQueue`, `LaneControl`) and the markers that order work on them without locks or worker waits.

## `DeviceQueue`, `Marker`, `LanePool`, and `LaneControl` (`src/lanes.rs`)

- **`QueueId` and `Marker`:** Every `DeviceQueue` has a process-unique opaque `QueueId` (allocated from a monotonic atomic counter). A `Marker` (`Copy`) carries `(QueueId, LaneId, u64)`: `LanePool::reached(marker)` calls `queue.completed() >= marker.value()` (one non-blocking atomic read) **only** if `queue.id() == marker.queue_id()`, returning `false` for markers from any other pool or previous device open, and backend `await_marker` calls reject foreign `QueueId`s with `Err(Invalid)`.
- **`LanePool<L>` (`1..=64` lanes) & `LanePoolBuilder`:**
  - Composed across one or more backends by calling `builder.reserve(count)` to claim contiguous `LaneId`s, opening backend queues at those IDs, calling `builder.set(first, queue)`, and finalizing an immutable `Arc<LanePool<L>>`.
  - Default `L = dyn DeviceQueue` exposes only the read-only `completed()` side. Typed pools (`LanePool<MyQueue>` for a backend's own queue type) let `StageGraph` stages borrow `&L` directly via `StageCx::lane_handle()` and expose a query view via `LanePool::as_queues()` (keep the `Arc<LanePool<dyn DeviceQueue>>` returned by `as_queues()` alive for the full lifetime of the typed pool!).
- **Placement & reserved lanes (`StageGraphSpec`):**
  - `set_reserved_lanes` sets aside dedicated lanes; `StageGraph::new` refuses a lane the pool lacks or a list that reserves every lane (`GraphError::Lanes`).
  - The `hash` given to `StageGraph::start` picks the quantum's root/home lane among the non-reserved lanes, so quanta started with one hash share a stream and a quantum's critical path stays on one stream.
  - Stages that do not continue a predecessor's lane select an allowed lane via `Placement::Random` (thread-local PRNG, zero shared atomic contention) or `Placement::Fixed(fn)` (deterministic mapping that also overrides predecessor lane continuation).
- **`LaneControl` & `RetireSlot`:** Shared lanes used by `StageGraph` implement `LaneControl`:
  - `await_marker(marker)`: enqueues a device-side wait behind `marker` without blocking the host.
  - `notify_retired(&Arc<RetireSlot>)` (`LaneControl`): registers a host callback storing the backend's completion status (`0` on success, non-zero error code on fault) in the `RetireSlot`, settled via `confirm_retired(status)`. A stage graph's frame waiting on the slot sits in the work pool's heap and is released once the slot arrived or the pool was declared dead (`LanePool::declare_dead`, called from the check set with `StageGraphSpec::set_health_check`). Because each caller supplies its own `Arc<RetireSlot>`, independent quanta sharing one lane never mix retirement statuses. `RetireSlot` is a plain status cell (arrived flag and status in one atomic word) and is thread safe; the waiting frame is held by the work pool, never by the slot. `LanePool::retired(slot)` is the readiness test: the slot arrived or the device was declared dead.
