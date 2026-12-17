# `euhedral-media` architecture

Start with the system architecture overview, then open the page for the subsystem you are changing. These pages describe the contracts, ownership domains, synchronization boundaries, and runtime flows of `euhedral-media`.

## Reading order

| Order | Document | Main question |
|---|---|---|
| 1 | [System architecture](01-system-architecture.md) | How do crate layers, modules, feature gates, thread-safety rules, and backend seams (`fake`, `nvdec`, `nvenc`) fit together? |
| 2 | [Decode and surface pools](02-decode-and-surface-pools.md) | How do `SurfacePool`, `CudaSurfacePool`, `BitstreamFraming`, `OpenGopFilter`, `DecodeSession`, and `NvdecDecoder` manage surfaces, markers, and deferred slot retirement? |
| 3 | [Encode and lock runner](03-encode-and-lock-runner.md) | How do two-key `EncodeSession`, `CompletionClock`, `KeyFrameLockRunner`, `NvencEncoder`, and `NvencBitstreamLocker` coordinate GPU submission and off-path bitstream locking? |
| 4 | [Faults and teardown](04-faults-and-teardown.md) | How do refusal contracts, FFI panic guards, sticky GPU poison, `Arc`-retained codec handles, and outward-in teardown prevent hangs and use-after-free? |

## Subsystem map

Arrows show how runtime media operations flow across `euhedral-media` subsystems, `euhedral-gpu` lanes, and `ControlPlaneLattice`. Dashed arrows show optional or feature-gated interactions.

```mermaid
flowchart TB
    CoreTypes["types.rs, audio.rs, error.rs, buf.rs (MediaBufPool)"]
    Bit["bitstream.rs (BitstreamFraming, coded_size, OpenGopFilter)"]
    Clock["completion_clock.rs (CompletionClock)"]
    Surface["surface.rs (SurfacePool, VideoSurface, SurfaceGuard)"]
    Decode["decode.rs (VideoDecoder, DecodeSession)"]
    Encode["encode.rs (VideoEncoder, EncodeSession)"]
    Runner["lock_runner.rs (BitstreamLocker, BitstreamLockRunner, KeyFrameLockRunner)"]
    Nvdec["nvdec/ (CudaSurfacePool, NvdecDecoder)"]
    Nvenc["nvenc/ (NvencEncoder, NvencBitstreamLocker)"]
    Gpu["euhedral-gpu (CudaGpu, Lane, Marker)"]
    Lattice["ControlPlaneLattice workers"]

    Decode -->|"filters open-GOP packets"| Bit
    Decode -->|"acquires / releases slots"| Surface
    Encode -->|"paces IDR and P locks"| Clock
    Encode -->|"submits due LockRequest"| Runner
    Runner -->|"acquires MediaBuf"| CoreTypes
    Runner <-->|"request / push ordered key frame"| Lattice
    Nvdec -.->|"implements VideoDecoder + SurfacePool"| Decode
    Nvdec -.->|"implements SurfacePool"| Surface
    Nvdec -.->|"falls back on NOT_SUPPORTED"| Clock
    Nvenc -.->|"implements VideoEncoder"| Encode
    Nvenc -.->|"implements BitstreamLocker"| Runner
    Nvdec -.->|"lent stream + readiness Marker"| Gpu
    Nvenc -.->|"lent stream + wait_marker + input Marker"| Gpu
```

## Quick lookup

| If you need to know... | Read |
|---|---|
| Which workspace crates `euhedral-media` depends on and which features exist | [System architecture](01-system-architecture.md) |
| How `CudaSurfacePool` allocates `Pitched` and `VmmExportable` slots and defers release behind a `Marker` | [Decode and surface pools](02-decode-and-surface-pools.md) |
| How `DecodeSession` handles `MediaError::Busy`, open-GOP filtering, and `hold_packet` | [Decode and surface pools](02-decode-and-surface-pools.md) |
| Why `EncodeSession` separates submit from bitstream lock and how epochs guard `flush()` | [Encode and lock runner](03-encode-and-lock-runner.md) |
| How `KeyFrameLockRunner` runs ordered locks on `ControlPlaneLattice` without extra OS threads | [Encode and lock runner](03-encode-and-lock-runner.md) |
| How `NvencEncoder` handles zero-copy registered surfaces versus host staging slots | [Encode and lock runner](03-encode-and-lock-runner.md) |
| How refusal contracts, GPU poison, FFI panic guards, and safe teardown order work | [Faults and teardown](04-faults-and-teardown.md) |

Every page defines its own boundary and links to its implementation anchors in `euhedral-media/src/`. Mermaid source stays inline in Markdown so compatible viewers render each diagram directly.

For application usage, public configuration defaults, and runnable examples, see [`euhedral-media/README.md`](../../euhedral-media/README.md).

## Maintaining the diagrams

Update the matching page in the same change whenever you modify module boundaries, trait contracts, surface pool lifecycles, lock-runner state transitions, or teardown rules.

Trace each changed arrow through its implementation anchor. State on every page whether arrows represent dependencies, data flow, callbacks, or state transitions. Keep optional and feature-gated paths visibly labeled.

Do not add measured speeds, hardware figures, file line counts, or delivery schedules to these pages. Use the source code for exact numeric defaults and branch conditions.
