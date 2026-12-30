# Decode and surface pools

## Surface pool seam and geometry

`SurfacePool` (`euhedral-media/src/surface.rs`) is a `Send + Sync`, non-blocking, fixed-capacity pool of `VideoSurface` slots configured by `SurfacePoolSpec` (`width`, `height`, `pixel_format`, `slots`).

- **`SurfaceLayout`:** Wraps `euhedral_memory::PitchedLayout` for up to three planes (`Nv12` / `P010` / `P012` 2 planes with half-height chroma; `Nv16` / `P210` 2 planes (4:2:2: luma plus an interleaved UV plane of full height); `Rgba8` / `Bgra8` / `Rgba10` / `Bgra10` 1 plane; `Yuv444P8` / `Yuv444P10` / `Yuv444P12` 3 full-resolution planes; `Iyuv` 3 planar 4:2:0 planes with half-pitch U/V). Constructors `SurfaceLayout::tight` and `SurfaceLayout::with_pitch` validate non-zero dimensions, even luma pitch for `Iyuv`, and overflow once at creation.
- **`VideoSurface` and `SurfaceGuard`:** Each acquired `VideoSurface` carries its logical `slot`, validated `layout`, `SurfaceMemory` (`DevicePtr(u64)` or `Host(MediaBuf)`), and `SurfaceGuard`. On the common slot-release path, `SurfaceGuard::Slot { pool, slot }` returns the slot on `Drop` without allocating.
- **Wake doorbell (`WakeDoorbell`):** Callers may install one reusable callback via `set_wake_doorbell(Some(cb))` and arm a one-shot notification via `arm_wake()`. `arm_wake()` returns `true` only when the pool is exhausted; if a slot is already free (or becomes free while arming), `arm_wake()` returns `false` so the caller never misses a wake.

## `CudaSurfacePool` and marker-gated deferred retirement

`CudaSurfacePool` (`euhedral-media/src/nvdec/surface_pool.rs`) implements `SurfacePool` over `euhedral-memory::cuda` with lock-free `FreeIndexStack` slot management and two backing modes (`CudaSurfaceMemoryMode`):

- **`Pitched` (default):** Allocates each slot via `PitchedAllocation` (`cuMemAllocPitch_v2`) using `pitched_element_bytes` (`4`, `8`, or `16`). Every slot uses the returned CUDA pitch for plane 0 (`Iyuv` uses half that pitch for U and V; all other formats share it uniformly across planes).
- **`VmmExportable`:** Allocates each slot as an exportable `VmmBlock` aligned to `vmm_pitch_alignment` (non-zero power of two, default `DEFAULT_VMM_PITCH_ALIGNMENT`). `export_shareable_handle(slot)` exports the platform handle (`ShareableHandle`) for cross-API import.

A downstream consumer may drop a `VideoSurface` while GPU kernels or copies are still reading or writing it on a CUDA lane. `CudaSurfacePool` prevents premature slot reuse through `attach_retirement(slot, lanes, marker)`:

1. When `NvdecDecoder` (or any caller) enqueues GPU work referencing `slot`, it attaches `(Arc<LanePool>, Marker)` to that slot.
2. When `VideoSurface` drops and calls `release(slot)`, `CudaSurfacePool` checks whether every attached marker has retired (`lanes.reached(marker) || lanes.is_dead()`).
3. If all attached markers have retired, the slot returns directly to `FreeIndexStack` and fires any armed `WakeDoorbell`.
4. If any marker is still in flight, the slot enters an internal `euhedral_memory::backend::Reaper` and stays unavailable until a later `reap()`, `try_acquire()`, `available()`, or `arm_wake()` observes `lanes.reached(marker) || lanes.is_dead()`.

```mermaid
stateDiagram-v2
    [*] --> Free: "CudaSurfacePool::new"
    Free --> Acquired: "try_acquire()"
    Acquired --> Free: "Drop -> release() when all markers reached or none attached"
    Acquired --> Deferred: "Drop -> release() while attached Marker is in flight"
    Deferred --> Free: "reap() / try_acquire() / available() when lanes.reached(marker) or dead"
```

## Bitstream framing and `OpenGopFilter`

`BitstreamFraming` (`euhedral-media/src/bitstream.rs`) normalizes container packet formats into decoder-ready byte streams:

- **H.264 (`avcC` or Annex-B):** Parses `avcC` length-prefix size (`1`, `2`, or `4`) and extracts SPS/PPS headers as Annex-B; accepts existing Annex-B headers directly.
- **HEVC (`hvcC` or Annex-B):** Parses `hvcC` length-prefix size and extracts VPS/SPS/PPS headers as Annex-B; accepts existing Annex-B headers directly.
- **AV1 (`av1C` or empty pass-through):** Parses MP4 `av1C` records or passes raw OBU streams straight through when `codec_config` is empty.
- **VP9, MPEG-1, MPEG-2, MPEG-4, VC-1, VP8, and JPEG:** Pass-through framing.
- **`sample_in_place`:** Converts length-prefixed NAL units to Annex-B in place (prepending headers on key frames). On malformed or truncated input, returns `Err(MediaError::Corrupt(_))` without mutating the caller's bytes.
- **`coded_size`:** Parses H.264 and HEVC SPS headers (including RBSP unescaping and scaling lists) to determine coded dimensions before decoder creation.

`OpenGopFilter` drops non-key leading pictures whose PTS precedes the first accepted key picture's PTS. `DecodeSession` checks `would_drop` before calling `VideoDecoder::feed` and calls `observe_accepted` only after `feed` returns `Ok(())`. If `feed` refuses a packet with `MediaError::Busy`, `OpenGopFilter` state does not advance.

## `DecodeSession` and `NvdecDecoder` runtime flow

`DecodeSession<D: VideoDecoder>` (`euhedral-media/src/decode.rs`) is a plain single-owner wrapper (`&mut self`) holding a decoder, an `OpenGopFilter`, a `Clock`, and an optional parked `EncodedPacket`:

- **`configure(&format)`:** Validates `format`, configures the backend, and clears any held packet and open-GOP state only if backend configuration succeeds.
- **`feed(packet, out)`:** Attempts to submit any held packet first. Returns `Err((packet, MediaError::Busy))` untouched if a held packet remains pending or the decoder reports `Busy`.
- **`hold_packet(packet)` / `try_feed_held(out)`:** Lets a caller park one refused packet so subsequent `advance(out)` calls retry it automatically as hardware queue space or surface slots open.
- **`probe()` / `waits()` / `arm_slot_wake()`:** Expose non-blocking hardware readiness, open wait timestamps, the count of accepted packets whose picture has not come out yet (`DecodeWaits::pending_decodes`, 0 after a flush or `EndOfStream`), and pool-exhaustion wake arming without polling loops.
- **Flush generation (`flush_generation()`):** `DecodeSession` (as well as `FakeVideoDecoder` and `NvdecDecoder` when driven directly) tracks a `u64` flush generation starting at `0` and wrapping-incremented by `flush()`. Every `DecodeOutput::Picture(DecodedPicture)` appended during `feed`, `try_feed_held`, `end_of_stream`, and `advance` is stamped with the active `flush_generation` on both `Ok` and `Err` return paths (including `Busy` refusals when a held packet drains a picture before the new packet is refused), letting downstream stages discard stale pre-flush pictures reliably.

`NvdecDecoder` (`euhedral-media/src/nvdec/decoder.rs`) implements `VideoDecoder` directly on a single `euhedral-gpu` CUDA lane:

1. **Dynamic load:** Loads `libnvcuvid.so.1` / `nvcuvid.dll` once via `Library::open` (missing library or symbols return `MediaError::BackendUnavailable`).
2. **Parser feed and slicing:** Converts incoming packets via `BitstreamFraming` and feeds `cuvidParseVideoData` in bounded slices (`parse_slice_bytes`, default `DEFAULT_PARSE_SLICE_BYTES`) so large access units do not monopolize a worker visit.
3. **Parser callbacks, max coded size, and surface budgeting:** `sequence`, `decode_picture`, and `display_picture` callbacks wrap their bodies in `catch_unwind` so no Rust panic crosses FFI. `sequence` resolves `(ulMaxWidth, ulMaxHeight)` via `resolve_max_coded_size` from `NvdecConfig::{max_coded_width, max_coded_height, coded_size_round_up}` clamped by `CUVIDDECODECAPS`, sizes internal decode surfaces via `choose_decode_surface_count` against optional `NvdecConfig::surface_memory_budget_bytes` (down to `min_surfaces`, capped at `MAX_DECODE_SURFACES`), and calls `cuvidReconfigureDecoder` in place when a subsequent sequence change fits within the active maximum coded size and no mappings or displayed pictures hold the decoder handle. Callers can inspect active allocations via `active_max_coded_size()` and `active_decode_surface_count()`.
4. **Backpressure (`Busy` refusal):** Before parsing a new packet, `NvdecDecoder::feed` checks whether queued hardware decodes reached `max_queued_decodes`, whether a prior sliced packet is still draining, or whether internal decode surfaces lack spare headroom. When full, it returns `Err((packet, MediaError::Busy))` untouched.
5. **Completion check and clock fallback:** `probe()` and `advance()` query `cuvidGetDecodeStatus`. On drivers where `cuvidGetDecodeStatus` returns `CUDA_ERROR_NOT_SUPPORTED`, `NvdecDecoder` falls back to its internal `CompletionClock` using its injected `Clock`.
6. **Lane-native 2D copy and `Marker`:** For each ready displayed picture, `advance()` acquires a free slot from the output `SurfacePool`, maps the NVDEC surface with `cuvidMapVideoFrame64` on the lent `euhedral-gpu` raw CUDA stream, enqueues pitched 2D device-to-device plane copies on that stream (2 planes for 4:2:0 `Nv12`/`P010`/`P012` or 3 full-resolution planes for 4:4:4 `Yuv444P8`/`Yuv444P10`/`Yuv444P12`), records a lane `Marker`, attaches that `Marker` to the output slot (via `CudaSurfacePool::attach_retirement` or an internal `Reaper` for custom pools), tracks the mapped NVDEC surface until its `Marker` retires before calling `cuvidUnmapVideoFrame64`, and emits `DecodeOutput::Picture(DecodedPicture { pts, surface, ready: Some(marker), flush_generation })`.
7. **Driver call timing counters (`NvdecDriverStats`):** `NvdecDecoder` accumulates plain per-owner `DriverCallStat` counters (`parse`, `decode_submit`, `map`, `unmap`, `create`, `reconfigure`, `query_status`) against `NvdecConfig::slow_driver_call_threshold_ns` (default `DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS`) with zero atomics or locks. Read or reset via `driver_stats()`, `take_driver_stats()`, and `reset_driver_stats()`. Because `cuvidParseVideoData` invokes parser callbacks synchronously on the calling thread, `parse` includes the time spent inside callbacks triggered during that call.

```mermaid
sequenceDiagram
    participant Owner as "Owner (&mut DecodeSession)"
    participant Dec as "NvdecDecoder"
    participant Cuvid as "libnvcuvid Parser / Decoder"
    participant Lane as "euhedral-gpu CUDA Lane"
    participant Pool as "CudaSurfacePool"
    participant Consumer as "Downstream GPU Consumer"

    Owner->>Dec: feed(EncodedPacket, out)
    Dec->>Cuvid: cuvidParseVideoData (sliced)
    Cuvid-->>Dec: sequence / decode_picture / display_picture callbacks
    Owner->>Dec: advance(out)
    Dec->>Cuvid: cuvidGetDecodeStatus (or CompletionClock fallback)
    Dec->>Pool: try_acquire() -> VideoSurface (slot)
    Dec->>Lane: submit_marked(cuvidMapVideoFrame64 + 2D Y/UV copy)
    Lane-->>Dec: ready Marker
    Dec->>Pool: attach_retirement(slot, lanes, ready)
    Dec-->>Owner: DecodeOutput::Picture(DecodedPicture { surface, ready })
    Owner->>Consumer: hand off (surface, ready)
    Consumer->>Lane: submit_marked_after([ready], kernel / readback) -> done_marker
    Consumer->>Pool: attach_retirement(slot, lanes, done_marker)
    Consumer->>Pool: drop(surface) -> release(slot) [deferred until done_marker]
    Pool->>Pool: reap() once lanes.reached(done_marker) -> slot Free + WakeDoorbell
```

## Android native-window decode

`AndroidVideoDecoder` on Android API 28 and later owns an acquired `NativeWindow` reference until codec teardown. The caller keeps the external window consumer alive through `shutdown`, which waits for teardown and runs outside lattice frames.

Packet admission uses a bounded input queue. Input capacity returns when the codec accepts a packet or the owner discards it. A refused packet is returned untouched. The decoder uses its event doorbell to signal asynchronous progress and failures. Call `advance` to collect output, including `DecodeOutput::Failed`. Flush and reconfiguration advance the decoder generation and invalidate older presentation buffers.

A decoded picture carries one `SurfaceMemory::Presentation` buffer. Consume it with `present_at` to request display at a CLOCK_MONOTONIC timestamp in nanoseconds, or discard it explicitly or by dropping it. NV12 and P010 describe 8-bit and 10-bit pictures logically. The window owns opaque storage.

The configurable identity history preserves the exact input timestamp and optional tag through output reordering. Silent packets age out without a corruption event. A picture that arrives after its identity expires is discarded and reported as a decoder failure.

## Implementation anchors

- [surface.rs](../../euhedral-media/src/surface.rs): `SurfacePool`, `SurfacePoolSpec`, `SurfaceLayout`, `SurfaceMemory`, `SurfaceGuard`, `VideoSurface`, and `WakeDoorbell`.
- [bitstream.rs](../../euhedral-media/src/bitstream.rs): `BitstreamFraming`, `coded_size`, and `OpenGopFilter`.
- [decode.rs](../../euhedral-media/src/decode.rs): `VideoDecoder`, `DecodeSession`, `DecodedPicture`, `DecodeOutput`, `DecodeProbe`, and `DecodeWaits`.
- [nvdec/surface_pool.rs](../../euhedral-media/src/nvdec/surface_pool.rs): `CudaSurfacePool`, `CudaSurfacePoolConfig`, `CudaSurfaceMemoryMode`, `export_shareable_handle`, `attach_retirement`, and `reap`.
- [stats.rs](../../euhedral-media/src/stats.rs): `DriverCallStat`, `NvdecDriverStats`, and `DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS`.
- [nvdec/config.rs](../../euhedral-media/src/nvdec/config.rs) and [nvdec/decoder.rs](../../euhedral-media/src/nvdec/decoder.rs): `NvdecConfig`, `NvdecDecoder`, `resolve_max_coded_size`, and `choose_decode_surface_count`.

See [encode and lock runner](03-encode-and-lock-runner.md) and [faults and teardown](04-faults-and-teardown.md).
