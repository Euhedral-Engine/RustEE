# RustEE Documentation

RustEE is a lock-free asynchronous scheduler and dataflow runtime for Rust, combining event-driven execution with non-blocking device timelines. Work executes as **Frames** (`Box`-owned units of work) pulled or requested from programmable **`LatticeSource`** streams by one pinned worker per CPU core. Timers, file and socket operations, HTTP/1.1-HTTP/3 streams, memory residency moves, and GPU stream retirements all surface as ordinary continuation frames -- without helper threads, channels, or hot-path locks.

## Documentation Map

| Guide | Audience & Focus |
|---|---|
| [`using/`](using/INDEX.md) | **Application developers and agents building on RustEE.** Runtime guarantees, composition patterns across frames, dataflow graphs, I/O, HTTP, planned memory, and GPUs, plus caller ownership, refusal, and teardown contracts. |
| [`optimizing/`](optimizing/INDEX.md) | **Performance engineering and workload tuning.** Trade-offs and concrete tuning knobs organized by bottleneck: cache/SMT/NUMA locality, batching vs. head-of-line blocking, zero-allocation steady state, kernel/NIC offloads, GPU/DMA pipelining, CPU idling, observability, and PGO/BOLT builds. |
| [`internals/`](internals/INDEX.md) | **Contributors and agents modifying RustEE crates.** Workspace layering, lock-free hot-path enforcement, internal synchronization and memory orderings, per-crate engine architecture, deterministic test harnesses, and Cargo/Bazel build rules. |

## Workspace Crate Layers

Crates form a strict acyclic dependency hierarchy enforced across all manifests by [`euhedral-gpu/tests/layering.rs`](../euhedral-gpu/tests/layering.rs). Higher layers depend only on lower layers.

| Layer | Crate | Role | Entry Point |
|---:|---|---|---|
| 0 | `euhedral-hashing` | Deterministic xxHash64 (`u64`) and `XXH32` avalanche mixing (`u32`) with UTF-16 string parity. | [`src/lib.rs`](../euhedral-hashing/src/lib.rs) |
| 1 | `euhedral-data-structures` | 128-byte cache-padded atomics, role-typed lock-free chunked queues, `ClaimCell`, `LifecycleMutex`/`HotScope`, and zero-allocation single-owner collections. | [`src/lib.rs`](../euhedral-data-structures/src/lib.rs) |
| 2 | `euhedral-hardware-utils` | Host CPU/cache/NUMA topology, `CpuSet`, thread pinning (`PinnedThreadExecutor`), and cgroup-aware `ResourceMonitor` pressure sampling. | [`src/lib.rs`](../euhedral-hardware-utils/src/lib.rs) |
| 3 | `euhedral-core` | `Frame`, `LatticeSource`, ingest sinks, `ControlPlaneLattice` (socket shards, core fragments, partitioned caches), routing, and lock-free metrics. | [`src/lib.rs`](../euhedral-core/src/lib.rs) |
| 4 | `euhedral-graph` | No-wait dataflow: `Completions`, `Sequencer`, `Lake`, `LanePool` / `LaneSource`, and pooled per-quantum `StageGraph` execution. | [`src/lib.rs`](../euhedral-graph/src/lib.rs) |
| 4 | `euhedral-io` | Non-blocking file, directory, TCP, UDP (`PKTINFO`/ECN/GSO/GRO), and Linux `SOL_TLS` kTLS operations (`io_uring`, positional fallback, Windows `IoRing`/IOCP). | [`src/lib.rs`](../euhedral-io/src/lib.rs) |
| 5 | `euhedral-net` | `#![forbid(unsafe_code)]` HTTP/1.1, HTTP/2, and HTTP/3 server (`EuhedralHttpServer`), client (`EuhedralHttpClient`), TLS 1.2/1.3, `AsyncDnsResolver`, and zero-copy `PieceChain`. | [`src/lib.rs`](../euhedral-net/src/lib.rs) |
| 5 | `euhedral-memory` | Location-agnostic memory budgets, admission planning, `SlotArena` / `ScratchArena`, multi-tier DMA `Mover`, `DeferredCalls`, and runtime-loaded CUDA backends. | [`src/lib.rs`](../euhedral-memory/src/lib.rs) |
| 6 | `euhedral-gpu` | Backend-neutral asynchronous GPU streams, shared lanes, cross-stream markers, frame retirements, runtime kernel compilation (`Module`), and CUDA Graph capture/replay. | [`src/lib.rs`](../euhedral-gpu/src/lib.rs) |
| 7 | `euhedral-benchmarks` | End-to-end control-plane throughput (`high_contention_throughput`), routing microbenchmarks (`push_path`), and idle worker/poll cost (`idle_polls`). | [`src/lib.rs`](../euhedral-benchmarks/src/lib.rs) |

## API Reference (`rustdoc`)

Pages under [`using/`](using/INDEX.md) explain mental models, cross-crate composition, and lifecycle contracts rather than duplicating method signatures. Generate searchable symbol-level documentation directly from workspace sources:

```sh
mise exec -- cargo doc --no-deps --workspace
# Include optional CUDA backends on euhedral-memory and euhedral-gpu:
mise exec -- cargo doc --no-deps --workspace --features euhedral-memory/cuda,euhedral-gpu/cuda
```
