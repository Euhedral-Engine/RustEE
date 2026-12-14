# Streams, Shared Lanes & `EventPool`

For full diagrams and ordering proofs, see [`docs/euhedral-gpu/02-lanes-and-events.md`](../../../../docs/euhedral-gpu/02-lanes-and-events.md).

## Two Stream Models: Owned `Stream` vs. Shared `Lane`

Every GPU stream opened via `Gpu::open_lanes`, `Gpu::open_lanes_at`, or [`open_shared_lanes`](../../../../euhedral-gpu/src/lanes/shared.rs) separates read-only timeline queries (`Timeline`, `Send + Sync`) from submission:

| Property | Owned Submitter (`Stream`: `CudaStream`, `FakeStream`) | Shared Handle (`Lane`: `CudaQueue`, `FakeQueue`) |
|---|---|---|
| Threading & Receiver | `Send + !Sync`; all enqueue, mark, span, and retire methods take `&mut self` (reentrant calls inside `submit` fail to compile). Travels by value in `retire_into`. | `Send + Sync` (`Stream::shared()` or `open_shared_lanes`); `submit`, `submit_marked`, `submit_marked_after`, `submit_held`, `mark`, and `LaneControl` take `&self`. |
| Submission Gating | Single owner submits directly; operations in one closure are contiguous on the stream. | Plain operations run concurrently under `SharedSubmitGuard`; cross-lane waits + graph replays, `submit_marked_after` with non-empty waits, and `raw_stream()` library calls serialize under `ExclusiveSubmitGuard` on [`SubmitGate`](../../../../euhedral-gpu/src/lanes/submit_gate.rs). |
| Marker Claim Timing | `mark()` reserves and records after `submit`; returns `Err(GpuError::Busy)` when full. | `submit_marked` and `submit_marked_after(waits, f)` validate all `waits` and reserve a marker before enqueuing waits or calling `f`: `Err(Invalid)` or `Err(Busy)` leaves the lane untouched. |
| Kept Host Buffers | Retained in [`Kept`](../../../../euhedral-gpu/src/lanes/kept.rs) (`Enqueue::keep`) and released by `confirm_retired(ticket)`. | Keeps no buffers on the lane; callers retain values in [`GraphHold`](../../../../euhedral-gpu/src/lanes/hold.rs) (`submit_held`, `replay_on`) and drop or `release()` them after retirement. |
| External Library Access | `raw_stream()` lends `RawStream<'_, R>` (`!Send + !Sync`) directly. | `LaneStream::raw_stream()` acquires `ExclusiveSubmitGuard` for the remainder of the closure and lends `RawStream<'_, R>` (`!Send + !Sync`) directly on the lane stream. |

**Cross-stream ordering boundary:** Streams order on the device only against markers from lanes opened in the same `open_lanes`, `open_lanes_at`, or `open_shared_lanes` call (`QueueId` membership check). Markers from another opening call return `Err(GpuError::Invalid)`.

**Non-reentrancy under exclusive lane access:** Do not re-enter the same shared lane (`submit*`, `mark`, `await_marker`, `replay_on`, or `SharedGraphCache::run*`) inside a closure that holds `ExclusiveSubmitGuard` (`submit_marked_after` with non-empty waits, or after calling `raw_stream()`). Doing so deadlocks on `CudaQueue` and panics deterministically on `FakeQueue`. When pairing `SharedGraphCache` with cross-lane waits, call `submit_marked` (empty waits) and pass `waits` to `SharedGraphCache::run_after`.

---

## Lock-Free `EventPool` (`src/event_pool/`)

Each CUDA stream manages its `StreamOptions::markers` event slots (`256` default) through the public, thread-safe (`Send + Sync`), lock-free [`EventPool`](../../../../euhedral-gpu/src/event_pool/mod.rs):

- **Pre-work reservation without skipped holes:** `EventPool::reserve(scan)` pops a free slot index (invoking `scan` once before returning `Err(GpuError::Busy)` if still empty). Monotonic sequence numbers (`1, 2, 3, ...`) are assigned only when `SlotReservation::record` succeeds; dropping, cancelling, or failing a reservation returns the slot immediately without consuming a sequence number.
- **Ordered scans and cross-lane pins:** `EventPool::scan` advances `done()` strictly in sequence order, holding a temporary `EventPin` while querying each event. `EventPool::pin(value)` acquires a reference-counted `EventPin` during cross-lane `cuStreamWaitEvent` calls; while pinned, `done()` and all other free slots keep progressing and the pinned slot returns to the pool once its final reference drops.

---

## `Kept` Values, Timed `Span`s, and `DeviceAttributes`

- **[`Kept`](../../../../euhedral-gpu/src/lanes/kept.rs) and [`GraphHold`](../../../../euhedral-gpu/src/lanes/hold.rs):** Owned streams retain `Enqueue::keep` values until `confirm_retired`. During `Sequence` recording, kept items freeze into a shared immutable hold referenced by the recording's live run, the `Graph`, and every replay (surviving even if `Graph` drops while a replay is in flight).
- **Timed `Span`s ([`src/lanes/spans.rs`](../../../../euhedral-gpu/src/lanes/spans.rs)):** Owned streams preallocate `StreamOptions::spans` (`16` default; `0` disables spans) pairs of timing events managed by the single-owner [`SpanBook`](../../../../euhedral-gpu/src/lanes/spans.rs) (`Err(GpuError::Busy)` when full).
- **`DeviceAttributes` ([`src/api/device.rs`](../../../../euhedral-gpu/src/api/device.rs)):** `CudaGpu::open` reads `MULTIPROCESSOR_COUNT`, `MAX_SHARED_MEMORY_PER_BLOCK_OPTIN`, and `MAX_THREADS_PER_MULTIPROCESSOR` once at open (failing `open` with `GpuError::Invalid` if non-positive or unsupported), so `gpu.attributes()` and `max_resident_threads()` make zero driver calls.
