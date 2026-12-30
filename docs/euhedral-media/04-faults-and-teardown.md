# Faults and teardown

This page explains how `euhedral-media` enforces refusal contracts, isolates FFI panics and missing runtime libraries, reacts to sticky GPU poison and dead lane pools, and orders teardown across shared handles so neither hardware codecs nor `ControlPlaneLattice` workers hang or touch freed resources. Arrows in the diagram show outward-in teardown order and fault propagation.

## Refusal contracts

Every bounded or validating boundary in `euhedral-media` obeys the refusal contract: a rejected call performs zero side effects and returns the caller's input untouched.

| Boundary | Refusal return | Guaranteed invariant |
|---|---|---|
| `BitstreamFraming::sample_in_place` | `Err(MediaError::Corrupt(_))` | Caller byte buffer is left unmodified. |
| `DecodeSession::feed` / `VideoDecoder::feed` | `Err((packet, err))` | `packet` returns untouched; `OpenGopFilter` and decoder queues do not advance. |
| `DecodeSession::hold_packet` | `Err(packet)` | Existing held packet stays intact; new `packet` returns untouched. |
| `DecodeSession::configure` / `NvdecDecoder::configure` | `Err(err)` | Failed config leaves prior working session and held state intact (invalid `VideoFormat` fails before touching backend). |
| `EncodeSession::submit` / `VideoEncoder::submit` | `Err((input, err))` | `input` returns untouched; bitstream buffer index and staging slots are not leaked. |
| `EncodeSession::configure` | `Err(MediaError::Busy)` | Active or delivered lock outcomes must be resolved before replacing the session, including after flush. Abandoned requests can be discarded. |
| `NvencEncoder::configure` | `Err(err)` | New session, bitstream buffers, host staging, headers, and matching surface registrations are staged before replacing the prior session; on failure the prior working session stays active. |
| `NvencEncoder::register_surfaces` | `Err(err)` | Overlapping or failed batch registration validates and stages before swapping; prior registered slots remain usable on failure. Incompatible `configure()` clears saved descriptors so stale pointers are never resurrected later. |
| `BitstreamLockRunner::try_submit` | `Err(req)` | `req` (including `on_done`) returns untouched when busy or shutting down. |
| `SurfacePool::set_wake_doorbell` | `Err(doorbell)` | Returns `doorbell` untouched if unsupported or contended. |
| `KeyFrameLockRunner::on_complete` | `Err(callback)` | Refuses duplicate registration and returns `callback` untouched. |
| `AudioDecoder::decode` / `AudioEncoder::encode` | `Err((input, err))` | Input packet or PCM block returns untouched. |

## Error taxonomy, missing libraries, and FFI panic containment

`MediaError` (`euhedral-media/src/error.rs`) separates recoverable backpressure, bad input, missing runtime libraries, and fatal device faults:

- **`MediaError::BackendUnavailable(String)`:** Returned when `libnvcuvid` (`nvcuvid.dll`) or `libnvidia-encode` (`nvEncodeAPI64.dll`) cannot be loaded or lacks a required symbol. Callers can fall back cleanly without panicking. A driver whose maximum NVENC API version is below the required 13.0 is refused with `MediaError::Unsupported` instead.
- **`MediaError::Busy`:** Transient capacity exhaustion (full decode queue, slice drain in progress, exhausted surface slots, full bitstream buffer ring, or busy host staging slots).
- **`MediaError::Driver { call, code, message }`:** Non-fatal native NVDEC or NVENC status error naming the failing call and driver code.
- **`MediaError::Gpu(GpuError)` and `MediaError::DeviceLost(String)`:** Fatal device, lane, or runner loss.
- **FFI panic containment:** Every `extern "C"` NVDEC parser callback (`sequence`, `decode_picture`, `display_picture` in `euhedral-media/src/nvdec/decoder.rs`) runs inside `std::panic::catch_unwind`. A caught panic records an internal error and returns `0` to `libnvcuvid`, surfacing as `MediaError::Driver` on the Rust side instead of unwinding across C frames.

## Sticky GPU poison and `LanePool::is_dead()`

`euhedral-media` shares `euhedral-gpu`'s sticky `Poison` and `euhedral-memory`'s `FailureDomain` (`Device::failure_domain().is_dead()` / `LanePool::is_dead()`):

- **Fault classification:** Driver errors classified as device faults (`euhedral_gpu::cuda::is_fault` or `is_nvenc_device_fault`, such as `CUDA_ERROR_ILLEGAL_ADDRESS`, `CUDA_ERROR_ECC_UNCORRECTABLE`, or `NV_ENC_ERR_DEVICE_NOT_EXIST`) notify the shared `CudaGpu` poison state and surface as `MediaError::DeviceLost` or `MediaError::Gpu(GpuError::Poisoned(_))`.
- **No driver teardown calls on a dead device:** Once `gpu.poisoned().is_some()`, `device.failure_domain().is_dead()`, or `lanes.is_dead()` is true:
  - `CudaSurfacePool` skips `cuMemFree` / `Vmm::free_vmm` in `BackingStore::drop`.
  - `NvdecDecoder` skips `cuvidDestroyDecoder`, `cuvidUnmapVideoFrame64`, and `cuvidDestroyVideoParser`.
  - `NvencEncoder` and `NvencSessionInner` skip `nvEncUnmapInputResource`, `nvEncUnregisterResource`, `nvEncDestroyBitstreamBuffer`, and `nvEncDestroyEncoder`.
- **No stranded surface slots or waiters:** When `lanes.is_dead()` becomes true, deferred surface retirements in `CudaSurfacePool` and custom pool `Reaper`s treat every pending marker as finished so slots release cleanly without waiting on a dead stream.

## Shared handle lifetimes and `KeyFrameLockRunner` shutdown

Because hardware decode copies and encoder bitstream locks can outlive a single owner visit (or even an owner's `Drop` / `configure`), both NVIDIA backends reference-count their native sessions:

- **NVDEC (`Arc<DecoderHandle>`):** Shared between `NvdecDecoder`, queued `DisplayedPicture`s, and every in-flight `MappedFrame`. `cuvidDestroyDecoder` executes in `DecoderHandle::drop` only after every mapped frame has been unmapped or dropped.
- **NVENC (`Arc<NvencSessionInner>`):** Shared between `NvencEncoder`, every `RegisteredSlot`, and `NvencBitstreamLocker`. It also retains `Arc<CudaQueue>` (the bound lane), the boxed `CUstream` passed to `nvEncSetIOCudaStreams`, all bitstream buffer handles, host staging allocations, and a cold-only `LifecycleMutex<Vec<*mut c_void>>` of `retired_registrations`. When `NvencEncoder` is dropped or reconfigured while a lattice worker is inside `nvEncLockBitstream`, `Arc<NvencSessionInner>` keeps the NVENC session, bitstream buffers, retired registrations, and bound CUDA stream valid until the worker exits `lock_bitstream`.
- **`KeyFrameLockRunner` shutdown:**
  - `complete_gracefully()` sets `finishing = true`, refuses new `try_submit` calls, lets any already-accepted lock finish and deliver its `LockOutcome`, and completes downstream once `in_flight` returns to `false` (protected by `FinishGuard` even if `on_done` unwinds).
  - `complete()` sets `finishing = true`, completes downstream immediately, takes any unpushed `staged` frame, homes the recycled key, and invokes the staged request's `on_done` with `MediaError::DeviceLost("bitstream lock runner completed")`.

## Outward-in teardown order

To release the CUDA primary context cleanly (so `Driver::primary_context_active(ordinal)` returns `false` and the device can reopen in the same process), drop components outward-in from highest layer to lowest layer:

```mermaid
flowchart TD
    Step1["1. Complete KeyFrameLockRunner (complete_gracefully or complete)"]
    Step2["2. Close ControlPlaneLattice (close_gracefully(bound).wait()) so all lock workers exit"]
    Step3["3. Drop DecodeSession / NvdecDecoder and EncodeSession / NvencEncoder (and any standalone BitstreamLocker)"]
    Step4["4. Drop in-flight VideoSurface values, then reap and drop CudaSurfacePool"]
    Step5["5. Drop SharedLanes / LanePool and CUDA modules or memory allocations"]
    Step6["6. Drop CudaGpu and any remaining Device Arc handles -> primary CUDA context releases"]

    Step1 --> Step2 --> Step3 --> Step4 --> Step5 --> Step6
```

Wait for `KeyFrameLockRunner` and lattice workers to finish before dropping `CudaGpu` so no worker holds an `Arc<NvencSessionInner>` (and therefore `Arc<CudaGpu>`) past shutdown.

## Implementation anchors

- [error.rs](../../euhedral-media/src/error.rs): `MediaError` taxonomy and conversions.
- [lock_runner.rs](../../euhedral-media/src/lock_runner.rs): `KeyFrameLockRunner::complete`, `complete_gracefully`, `FinishGuard`, Dekker handshake, and `BitstreamLockFrame::drop` replacement.
- [nvdec/surface_pool.rs](../../euhedral-media/src/nvdec/surface_pool.rs): `BackingStore::drop`, `is_device_poisoned`, and deferred `Reaper` release.
- [nvdec/decoder.rs](../../euhedral-media/src/nvdec/decoder.rs): `DecoderHandle::drop`, `catch_unwind` parser callbacks, and `MappedFrame` teardown.
- [nvenc/session.rs](../../euhedral-media/src/nvenc/session.rs) and [nvenc/encoder.rs](../../euhedral-media/src/nvenc/encoder.rs): `NvencSessionInner::drop`, `retire_registration`, `InputUnmapGuard`, staged `configure`, and `is_poisoned`.
