# Streams, Shared Lanes & `MarkerRing`

## Two Stream Models: Owned `Stream` vs. Shared `Lane`

Every GPU stream opened via `Gpu::open_lanes` / `open_lanes_at` (`open_lane_sources` or `open_shared_lanes` in [`src/lanes.rs`](../../../../euhedral-gpu/src/lanes.rs)) separates read-only timeline queries (`DeviceQueue`, `Sync`) from work submission in one of two ways:

| Property | Owned Submitter (`Stream`, e.g. `CudaStream`) | Shared Handle (`Lane`, e.g. `CudaQueue`) |
|---|---|---|
| Threading & Receiver | `Send + !Sync`; all enqueue/mark/retire methods take `&mut self` (reentrant calls inside `submit` fail to compile, pinned by `tests/ownership.rs`). Lives inside a `LaneSource` or travels by value in `retire_into`. | `Send + Sync + Clone` (`Stream::shared()` or `open_shared_lanes`); `submit`, `submit_marked`, `submit_marked_after`, `mark`, and `LaneControl` take `&self`. Used directly by `StageGraph<Q, L>` stages via `cx.lane_handle()`. |
| Contiguity & Locking | Closure operations are strictly contiguous on the stream; borrow checker replaces locking. | CUDA driver serializes calls per `CUstream`; operations inside one `submit*` closure execute without host locks (interleaving with other workers only between closures). |
| Marker Claim Timing | `mark()` claims and records after `submit`; returns `Err(Busy)` (`Ok(None)` in `LaneSubmit`) if ring is full, letting `LaneSource` stall and mark next visit. | `submit_marked` and `submit_marked_after(waits, f)` validate all `waits` up front and **reserve the marker number before enqueuing any waits or work**: `Err(Invalid)` or `Err(Busy)` leaves **zero** waits or work on the stream so `StageError::Retry` is idempotent! |
| Kept Host Buffers | Owns a `PlainQueue` (`Enqueue::keep`) released lock-free in `confirm_retired(ticket)`. | Keeps **zero** host buffers; the calling `Stage` holds buffers in its quantum and releases them in `Stage::retired` so another party's retirement never frees them early. |
| External Library Access | `LaneSubmit::raw` lends raw `CUstream` (item enters context via `Device::enter`). | `LaneStream::raw_stream()` lends `RawStream<'_, R>` (`!Send`, confined to closure and thread); marker claim still precedes the closure. |

**Cross-stream ordering boundary:** Streams only order on the device against markers from lanes opened in the **same** `open_lanes` / `open_lanes_at` call (`QueueId` membership check). Markers from another `open_lanes_at` call -- even on the same GPU -- return `Err(GpuError::Invalid)` on `await_marker` (and route to `LaneCx::bridges` in `LaneSource`).

---

## Lock-Free `MarkerRing` and `SlotPins` Dekker Handshake (`src/ring.rs`)

Each stream owns a [`MarkerRing`](../../../../euhedral-gpu/src/ring.rs) of `StreamOptions::markers` event slots (`256` default; Loom-modeled under `ring::loom`), allowing any number of threads to reserve markers, await them from peer streams, and scan completions without locks:

- **Three atomic state arrays (`claimed`, `recorded`, `done`):**
  - Markers are numbered `1, 2, 3, ...`, mapping marker `v` to ring slot `v % n`.
  - `MarkerRing::reserve(scan)` checks `value - n <= done` (running `scan` once if the ring looks full before returning `Err(GpuError::Busy)`), verifies `pins[slot] == 0` (`SeqCst`), and claims `value = claimed + 1` via `AcqRel` CAS. Because `reserve` runs *ahead* of work submission, `Claim::record` afterwards can never be refused; if the work or event record fails (or `Claim` drops unrecorded), `recorded[slot]` stores `(v << 1) | 1` (**skipped** hole) with `Release` ordering so `done` still advances past it without querying an unrecorded event.
  - Completion scans walk numbers strictly in order after `done` (`Acquire` load of `recorded[slot]`), halting at the first number whose `(v << 1)` has not been published yet (preventing an older cycle's completed event in `slot` from being mistaken for `v` while `v`'s claimant is mid-`cuEventRecord`!) or whose backend event is `Query::Pending`.
- **Preventing slot reuse under concurrent awaiters (`SlotPins` `SeqCst` Dekker handshake):**
  If stream B finds marker `v` incomplete and calls `cuStreamWaitEvent` on `slot = v % n` just as stream A sees `v` complete and re-records `v + n` into `slot`, stream B could accidentally wait on `v + n` (potentially deadlocking). `SlotPins` eliminates this race without locks:
  1. **Claimant (`reserve`):** After winning `claimed = w` (having already confirmed `w - n` completed), executes `reserved.fetch_max(w, SeqCst)` (and if a concurrent awaiter raised `pins[slot]` in the meantime, waits/handles the pin over one driver call or yields the number as skipped rather than overwriting a pinned event).
  2. **Awaiter:** Increments `pins[slot].fetch_add(1, SeqCst)` (`Pin` guard) and then reads `reserved.load(SeqCst)`: if `reserved >= v + n`, `v` has already completed so the awaiter drops `Pin` immediately and enqueues **no** device wait! Otherwise `slot` is guaranteed to hold `v`'s event until `Pin::drop` executes `fetch_sub(1, SeqCst)` after `cuStreamWaitEvent` returns.

---

## `Kept` Values, Timed `Span`s, and `DeviceAttributes`

- **[`Kept`](../../../../euhedral-gpu/src/kept.rs):** Owned streams push `Enqueue::keep(val)` items into a single-owner `PlainQueue` tagged with the next retirement number, dropping them in `confirm_retired`. During `Sequence` recording, kept items freeze into an immutable `Arc<[Box<dyn Any + Send + Sync>]>` shared by the recording's live run, the `Graph` (replaced on `rerecord`), and every `replay` (which hands a clone of the `Arc` to the replaying stream until its post-replay retirement confirms, surviving even if `Graph` drops while the replay is in flight).
- **Timed `Span`s ([`src/spans.rs`](../../../../euhedral-gpu/src/spans.rs)):** Each stream preallocates `StreamOptions::spans` (`16` default; `0` disables spans) pairs of timing events managed by [`IndexPool`](../euhedral-data-structures/collections.md) for `O(1)` `span_begin` / release (`Err(Busy)` when all slots are open or unread).
- **`DeviceAttributes` ([`src/api.rs`](../../../../euhedral-gpu/src/api.rs)):** `CudaGpu::open` reads `MULTIPROCESSOR_COUNT`, `MAX_SHARED_MEMORY_PER_BLOCK_OPTIN` (attribute `97`, CUDA 9+), and `MAX_THREADS_PER_MULTIPROCESSOR` once at open (failing `open` with `Invalid` if non-positive or unsupported) so `gpu.attributes()` and `max_resident_threads()` are pure register/struct copies with zero driver calls.
