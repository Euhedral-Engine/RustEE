# Streams, Shared Lanes & `EventPool`

## Two Stream Models: Owned `Stream` vs. Shared `Lane`

Every GPU stream opened via `Gpu::open_lanes` / `open_lanes_at` (`open_shared_lanes` in [`src/lanes/shared.rs`](../../../../euhedral-gpu/src/lanes/shared.rs)) separates read-only timeline queries (`Timeline`, `Sync`) from work submission in one of two ways:

| Property | Owned Submitter (`Stream`, e.g. `CudaStream`) | Shared Handle (`Lane`, e.g. `CudaQueue`) |
|---|---|---|
| Threading & Receiver | `Send + !Sync`; all enqueue/mark/retire methods take `&mut self` (reentrant calls inside `submit` fail to compile, pinned by `tests/ownership.rs`). Travels by value in `retire_into`. | `Send + Sync + Clone` (`Stream::shared()` or `open_shared_lanes`); `submit`, `submit_marked`, `submit_marked_after`, `mark`, and `LaneControl` take `&self`. Used directly by `StageGraph<Q, L>` stages via `cx.lane_handle()`. |
| Contiguity & Locking | Closure operations are strictly contiguous on the stream; borrow checker replaces locking. | CUDA driver serializes calls per `CUstream`; operations inside one `submit*` closure execute without host locks (interleaving with other workers only between closures). |
| Marker Claim Timing | `mark()` claims and records after `submit`; returns `Err(Busy)` if the ring is full. | `submit_marked` and `submit_marked_after(waits, f)` validate all `waits` up front and **reserve the marker number before enqueuing any waits or work**: `Err(Invalid)` or `Err(Busy)` leaves **zero** waits or work on the stream so `StageError::Retry` is idempotent! |
| Kept Host Buffers | Owns a `PlainQueue` (`Enqueue::keep`) released lock-free in `confirm_retired(ticket)`. | Keeps **zero** host buffers; the calling `Stage` holds buffers in its quantum and releases them in `Stage::retired` so another party's retirement never frees them early. |
| External Library Access | Inside `submit`, `raw_stream()` lends the stream as for a lane. | `LaneStream::raw_stream()` lends `RawStream<'_, R>` (`!Send`, confined to closure and thread); marker claim still precedes the closure. |

**Cross-stream ordering boundary:** Streams only order on the device against markers from lanes opened in the **same** `open_lanes` / `open_lanes_at` call (`QueueId` membership check). Markers from another `open_lanes_at` call -- even on the same GPU -- return `Err(GpuError::Invalid)` on `await_marker` (a frame behind a foreign marker waits for it with its own `Wait`).

---

## Lock-Free `EventPool` (`src/event_pool/`)

Each stream manages its `StreamOptions::markers` event slots (`256` default; Loom-modeled under `event_pool::loom`) through a public lock-free [`EventPool`](../../../../euhedral-gpu/src/event_pool/mod.rs) backed by `FreeIndexStack`:

- **Pre-work reservation without skipped holes:** `EventPool::reserve(scan)` pops a free slot index (calling `scan` once before returning `Err(GpuError::Busy)` when empty). Sequence numbers (`1, 2, 3, ...`) are assigned only when `SlotReservation::record` succeeds; dropping, cancelling, or failing a reservation returns the slot immediately without consuming a sequence number.
- **Reference-counted pins and ordered scans:** Publishing a recorded sequence raises the slot's owner reference (`refs = 1`) and records its active sequence-to-slot mapping. `EventPool::scan` walks live sequences strictly in order after `done`, holding a temporary `EventPin` while querying each event and dropping the pool's owner reference on the unique scanner that advances `done`. `EventPool::pin(value)` acquires a reference-counted `EventPin` for cross-lane `cuStreamWaitEvent` calls; while pinned, `done` and other free slots continue progressing and the pinned slot returns to `FreeIndexStack` as soon as its last reference drops.

---

## `Kept` Values, Timed `Span`s, and `DeviceAttributes`

- **[`Kept`](../../../../euhedral-gpu/src/lanes/kept.rs):** Owned streams push `Enqueue::keep(val)` items into a single-owner `PlainQueue` tagged with the next retirement number, dropping them in `confirm_retired`. During `Sequence` recording, kept items freeze into an immutable `Arc<[Held]>` shared by the recording's live run, the `Graph` (replaced on `rerecord`), and every `replay` (which hands a clone of the `Arc` to the replaying stream until its post-replay retirement confirms, surviving even if `Graph` drops while the replay is in flight).
- **Timed `Span`s ([`src/lanes/spans.rs`](../../../../euhedral-gpu/src/lanes/spans.rs)):** Each stream preallocates `StreamOptions::spans` (`16` default; `0` disables spans) pairs of timing events managed by [`SpanBook`](../../../../euhedral-gpu/src/lanes/spans.rs) (`IndexPool` from [`euhedral-data-structures`](../euhedral-data-structures/collections.md)) for `O(1)` `span_begin` / release (`Err(Busy)` when all slots are open or unread).
- **`DeviceAttributes` ([`src/api/device.rs`](../../../../euhedral-gpu/src/api/device.rs)):** `CudaGpu::open` reads `MULTIPROCESSOR_COUNT`, `MAX_SHARED_MEMORY_PER_BLOCK_OPTIN` (attribute `97`, CUDA 9+), and `MAX_THREADS_PER_MULTIPROCESSOR` once at open (failing `open` with `Invalid` if non-positive or unsupported) so `gpu.attributes()` and `max_resident_threads()` are pure register/struct copies with zero driver calls.
