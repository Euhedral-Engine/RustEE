# System architecture

## Crate role and downward-only dependency graph

`euhedral-media` provides backend-neutral video and audio media primitives on the RustEE control plane. Applications parse bitstream framing, pace hardware completion deadlines, pool pitched video surfaces, drive single-owner decode and encode sessions, and run off-path encoder bitstream locks on `ControlPlaneLattice` without taking hot-path locks.

`tests/layering.rs` enforces a strict directed acyclic graph across workspace manifests. `euhedral-media` sits at Layer 7 and depends only on lower layers.

```mermaid
flowchart TB
    Media["Layer 7: euhedral-media (default, fake, nvdec, nvenc, nvidia, cuda)"] --> Gpu["Layer 6: euhedral-gpu (CudaGpu, Lane, LaneEnqueue, LaneStream)"]
    Media --> Mem["Layer 5: euhedral-memory (PitchedLayout, PitchedAllocation, Vmm, PinnedHost, ExternalSemaphore, Reaper)"]
    Media --> Graph["Layer 4: euhedral-graph (Clock, LaneId, LanePool, Marker)"]
    Media --> Core["Layer 3: euhedral-core (ControlPlaneLattice, Frame, LatticeSource, KeySlot, DownstreamSlot)"]
    Media --> Ds["Layer 1: euhedral-data-structures (PlainQueue, FreeIndexStack, ClaimCell, LifecycleMutex, HotScope)"]

    Gpu --> Mem
    Gpu --> Graph
    Gpu --> Core
    Gpu --> Ds
    Mem --> Graph
    Mem --> Core
    Graph --> Core
    Core --> Ds
```

Solid arrows mark unconditional dependencies. Under default features, `euhedral-media` enables `default-features = false` on `euhedral-gpu`, `euhedral-memory`, and `euhedral-graph`, so building `euhedral-media` for hosts other than Android requires no GPU driver or media SDK. Android builds link the platform NDK media and native window libraries and support API level 28 and later.

When `nvdec`, `nvenc`, `nvidia`, or `cuda` is enabled, `euhedral-media` turns on `euhedral-memory/cuda` and `euhedral-gpu/cuda` and loads `libnvcuvid` (`nvcuvid.dll` on Windows) and `libnvidia-encode` (`nvEncodeAPI64.dll` on Windows) dynamically at runtime through `euhedral_memory::cuda::loader::Library`. No link-time CUDA or Video Codec SDK is required.

## Module layout

`euhedral-media/src/` keeps all backend-neutral primitives in top-level modules re-exported from `src/lib.rs`, and exposes backends through their own modules. Cargo features select the fake and NVIDIA backends. The target OS selects the Android backend.

```mermaid
flowchart LR
    Lib["src/lib.rs (public re-exports)"]
    Types["types.rs, audio.rs, error.rs"]
    Buf["buf.rs (MediaBufPool, MediaBuf)"]
    Bit["bitstream.rs (BitstreamFraming, coded_size, OpenGopFilter)"]
    Clock["completion_clock.rs (CompletionClock)"]
    Surface["surface.rs (SurfacePool, VideoSurface, SurfaceGuard)"]
    Decode["decode.rs (VideoDecoder, DecodeSession)"]
    Encode["encode.rs (VideoEncoder, EncodeSession, IntraRefreshConfig)"]
    Stats["stats.rs (DriverCallStat, NvdecDriverStats, NvencDriverStats)"]
    Runner["lock_runner.rs (BitstreamLocker, BitstreamLockRunner, KeyFrameLockRunner)"]
    Android["android (AndroidVideoDecoder, NativeWindow)"]
    Fake["fake/ (FakeSurfacePool, fake codecs, FakeBitstreamLocker)"]
    Nvdec["nvdec/ (CudaSurfacePool, NvdecDecoder, NvdecConfig)"]
    Nvenc["nvenc/ (NvencEncoder, NvencBitstreamLocker, NvencConfig)"]

    Lib --> Types
    Lib --> Buf
    Lib --> Bit
    Lib --> Clock
    Lib --> Surface
    Lib --> Decode
    Lib --> Encode
    Lib --> Stats
    Lib --> Runner
    Lib -.->|"target_os = android"| Android
    Lib -.->|"feature = fake"| Fake
    Lib -.->|"feature = nvdec"| Nvdec
    Lib -.->|"feature = nvenc"| Nvenc
```

| Module | Main public types | Responsibility |
|---|---|---|
| `types.rs` | `VideoCodec`, `PixelFormat`, `ColorInfo`, `Rational`, `Timestamp`, `VideoFormat`, `EncodedPacket`, `AccessUnit` | Codec/format descriptors (H.264, HEVC, AV1, VP9, MPEG-1/2/4, VC-1, VP8, JPEG; NV12, P010, P012, RGBA/BGRA 8-bit and 10-bit, YUV 4:2:2 8-bit and 10-bit (NV16, P210), YUV 4:4:4 8-bit, 10-bit and 12-bit, IYUV), explicit discriminant conversions, validated dimensions/rates, and packet wrappers. |
| `audio.rs` | `ChannelRole`, `AudioLayout`, `SampleFormat`, `AudioFormat`, `PcmBlock`, `AudioDecoder`, `AudioEncoder` | Channel layouts, PCM descriptors, and synchronous single-owner audio codec seams. |
| `error.rs` | `MediaError` | Unified value error enum covering config validation, refusal (`Busy`), bitstream corruption, driver faults, missing libraries (`BackendUnavailable`), GPU errors, and layout errors. |
| `buf.rs` | `MediaBufPool`, `MediaBuf`, `DEFAULT_MAX_RETAINED_CAPACITY` | Lock-free reusable byte buffer pool that returns capacity on `MediaBuf` drop and caps retained vector capacity. |
| `bitstream.rs` | `BitstreamFraming`, `coded_size`, `OpenGopFilter` | `avcC`, `hvcC`, `av1C`, and Annex-B framing; H.264/HEVC SPS coded dimensions; open-GOP leading-picture dropping. |
| `completion_clock.rs` | `CompletionClock`, `CompletionClockConfig` | Deterministic EWMA predictor for hardware decode and encode completion deadlines driven by caller-supplied `Instant` values. |
| `surface.rs` | `SurfacePool`, `SurfacePoolSpec`, `SurfaceLayout`, `SurfaceMemory`, `SurfaceGuard`, `VideoSurface`, `WakeDoorbell` | Fixed-capacity video surface pool trait, `PitchedLayout` geometry builders, zero-allocation slot release guard, and wake doorbell seam. |
| `decode.rs` | `VideoDecoder`, `DecodeSession`, `DecodedPicture`, `DecodeOutput`, `DecodeProbe`, `DecodeWaits` | Single-owner asynchronous video decoder trait and session wrapper managing open-GOP filtering, flush-generation stamping, and parked `Busy` packets. |
| `encode.rs` | `VideoEncoder`, `EncodeSession`, `EncodeConfig`, `IntraRefreshConfig`, `EncodeInput`, `EncodeMeta`, `EncodeStatus`, `RateControl`, `EncodePreset`, `EncodeTuning`, `SplitFrameMode`, `MultiPassMode` | Single-owner asynchronous video encoder trait, gradual intra-refresh configuration, and two-key session coordinating frame submits, input consumption, and due bitstream locks. |
| `stats.rs` | `DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS`, `DriverCallStat`, `NvdecDriverStats`, `NvencDriverStats` | Plain non-atomic per-owner timing counters for NVDEC and NVENC driver calls with configurable slow-call thresholds. |
| `lock_runner.rs` | `BitstreamLocker`, `BitstreamLockRunner`, `KeyFrameLockRunner`, `LockRequest`, `LockOutcome`, `LockCallback` | Off-path bitstream lock seam and built-in ordered key-frame `LatticeSource`. |
| `android` | `AndroidVideoDecoder`, `AndroidDecoderConfig`, `NativeWindow` | Asynchronous H.264, HEVC, and AV1 decode directly to a native window. |
| `fake/` | `FakeSurfacePool`, `FakeVideoDecoder`, `FakeVideoEncoder`, `FakeBitstreamLocker`, `FakeAudioDecoder`, `FakeAudioEncoder` | Deterministic, wall-clock-free test doubles (`feature = "fake"`). |
| `nvdec/` | `CudaSurfacePool`, `CudaSurfacePoolConfig`, `CudaSurfaceMemoryMode`, `NvdecDecoder`, `NvdecConfig`, `resolve_max_coded_size`, `choose_decode_surface_count`, `NVCUVID_LIBRARY`, `codec_to_cuda`, `pixel_format_to_cuda` | Runtime-loaded `libnvcuvid` hardware video decoder and CUDA pitched/VMM surface pool (`feature = "nvdec"`). |
| `nvenc/` | `NvencEncoder`, `NvencBitstreamLocker`, `NvencConfig`, `NvencSurfaceRegistration`, `NVENCODE_LIBRARY`, `NvencGuid`, `codec_to_nvenc_guid`, `pixel_format_to_nvenc`, `validate_codec_pixel_format` | Runtime-loaded `libnvidia-encode` / `nvEncodeAPI64.dll` hardware video encoder and thread-safe bitstream locker (`feature = "nvenc"`). |

## Feature gates and unsafe boundary

The Android target enables the decoder independently of Cargo features. Its unsafe boundary covers NDK bindings and platform notification calls.

| Feature | Enables | `unsafe` policy |
|---|---|---|
| `default = []` | Core types, pools, bitstream utilities, completion clock, codec seams, sessions, `KeyFrameLockRunner` | `#![deny(unsafe_code)]` with narrowly scoped platform allowances |
| `fake` | Deterministic fake surface pool, fake codecs, fake bitstream locker | Safe Rust throughout the fake backend |
| `nvdec` | `euhedral-memory/cuda`, `euhedral-gpu/cuda`, `euhedral_media::nvdec` | `#![deny(unsafe_code)]` with narrow, documented FFI allowances inside `src/nvdec/` |
| `nvenc` | `euhedral-memory/cuda`, `euhedral-gpu/cuda`, `euhedral_media::nvenc` | `#![deny(unsafe_code)]` with narrow, documented FFI allowances inside `src/nvenc/` |
| `nvidia` | `nvdec` + `nvenc` | Same narrow FFI boundary |
| `cuda` | Alias for `nvidia` used by workspace device builds and GPU tests | Same narrow FFI boundary |

`nvdec` and `nvenc` compile independently. When both are enabled, `NvencEncoder::register_cuda_surface_pool` provides a convenience helper that registers every slot of a `CudaSurfacePool` directly.

## Thread safety and ownership boundaries

`euhedral-media` splits state into plain single-owner sessions and shared lock-free coordination boundaries:

- **Plain single-owner (`Send`, driven via `&mut self`):** `VideoDecoder`, `DecodeSession`, `VideoEncoder`, `EncodeSession`, `AudioDecoder`, `AudioEncoder`, `OpenGopFilter`, `CompletionClock`, `NvdecDecoder`, and `NvencEncoder`. One owner drives each instance at a time; no internal mutex or atomic wraps single-owner state.
- **Shared lock-free (`Send + Sync`):** `MediaBufPool`, `SurfacePool`, `VideoSurface`, `SurfaceGuard`, `CudaSurfacePool`, `BitstreamLocker`, `BitstreamLockRunner`, `KeyFrameLockRunner`, and `NvencBitstreamLocker`.
- **Android decode** uses a dedicated owner thread for native codec calls. The public decoder is `Send` and takes requests from one caller at a time.
- **Zero extra OS threads for NVIDIA:** Neither `NvdecDecoder` nor `NvencEncoder` spawns background threads. Decode copies and encode submissions run on `euhedral-gpu` CUDA lanes (`Lane::submit` / `LaneStream::raw_stream`), and encoder bitstream locks run on `ControlPlaneLattice` workers via `KeyFrameLockRunner` (or any custom `BitstreamLockRunner`).

## Backend seams and fake parity

Every higher-layer pipeline targets the traits rather than concrete NVIDIA types:

- `SurfacePool` abstracts fixed-capacity video surface storage, free-slot queries, and one-shot wake notifications.
- `VideoDecoder` and `VideoEncoder` abstract hardware decode and encode operations while preserving identical refusal contracts.
- `BitstreamLocker` and `BitstreamLockRunner` decouple hardware bitstream locking from the execution vehicle that runs each lock.
- `fake::*` mirrors all refusal paths, pool exhaustion and wake behavior, open-GOP interactions, two-key lock dispatch, and epoch-safe flush without a GPU driver or wall clock.

## Implementation anchors

- The crate root declares feature and target gates and the default unsafe-code lint. [Crate root](../../euhedral-media/src/lib.rs)
- [types.rs](../../euhedral-media/src/types.rs), [audio.rs](../../euhedral-media/src/audio.rs), [error.rs](../../euhedral-media/src/error.rs), and [buf.rs](../../euhedral-media/src/buf.rs): core value types, audio seams, unified errors, and `MediaBufPool`.
- [bitstream.rs](../../euhedral-media/src/bitstream.rs) and [completion_clock.rs](../../euhedral-media/src/completion_clock.rs): framing, SPS parsing, open-GOP filter, and adaptive completion pacing.
- [surface.rs](../../euhedral-media/src/surface.rs), [decode.rs](../../euhedral-media/src/decode.rs), [encode.rs](../../euhedral-media/src/encode.rs), [stats.rs](../../euhedral-media/src/stats.rs), and [lock_runner.rs](../../euhedral-media/src/lock_runner.rs): core media seams, sessions, and driver timing stats.
- [fake/mod.rs](../../euhedral-media/src/fake/mod.rs), [nvdec/mod.rs](../../euhedral-media/src/nvdec/mod.rs), and [nvenc/mod.rs](../../euhedral-media/src/nvenc/mod.rs): backend roots.

See [decode and surface pools](02-decode-and-surface-pools.md), [encode and lock runner](03-encode-and-lock-runner.md), and [faults and teardown](04-faults-and-teardown.md).
