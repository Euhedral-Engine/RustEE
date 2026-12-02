# RustEE Internals

RustEE executes every computation, timer, file/socket completion, memory reclamation order, and GPU retirement as a `Frame` routed across core-pinned workers with zero locks and zero heap allocations on steady-state hot paths. Because Rust has no tracing garbage collector, changing runtime state (`RoutingState`, edge parents, CPU caches, `Lake` generations) reaches workers through per-reader lock-free mailboxes and thread-local views rather than shared atomic locks or epoch barriers, while single-owner state inside frames and `LatticeSource`s relies on structural move ownership (`FrameBox`, `TypedFrame`) and serialized entry (`SourceCell`).

Every change to a workspace crate is mechanically policed by compile-time lints (`clippy.toml`), source-tree scanners (`lock_scanner.rs`, `layering.rs`, `toolchain_pin.rs`), model checkers (`loom`, Miri), and dual Cargo/Bazel build verification.

For the top-level workspace overview, see [`../INDEX.md`](../INDEX.md). For application APIs and caller contracts, consult [`../using/INDEX.md`](../using/INDEX.md); for workload tuning and performance trade-offs, consult [`../optimizing/INDEX.md`](../optimizing/INDEX.md).

## Sections

| Section | Focus | Start Here |
|---|---|---|
| [Architecture](architecture/INDEX.md) | Strict 8-layer crate DAG, feature worlds, unsafe-code boundaries, standing refusal/ownership invariants, and Java-port parity rules. | [architecture/INDEX.md](architecture/INDEX.md) |
| [Concurrency & Synchronization](concurrency/INDEX.md) | Hot-path lock ban, `HotScope` and `LifecycleMutex`, `SourceCell` / `ClaimCell` / `DownstreamSlot` / `KeySlot` memory orderings, and the cells-and-views reclamation model. | [concurrency/INDEX.md](concurrency/INDEX.md) |
| [Build, Testing & Benchmarks](build-and-testing/INDEX.md) | Dual Cargo + Bazel (`bazel-gen`) workflow, deterministic virtual-time/fake-backend harnesses, Loom, Miri shards, GPU skip enforcement, and control-plane benchmarking. | [build-and-testing/INDEX.md](build-and-testing/INDEX.md) |
| [Crate Deep Dives](crates/INDEX.md) | Implementation internals, data layouts, state machines, drop orders, and internal glossaries for all 10 workspace crates (Layers 0 through 7). | [crates/INDEX.md](crates/INDEX.md) |

## Quick Routing by Task

- **Adding a dependency, feature flag, or test target:** read [Layering & Dependencies](architecture/layering-and-dependencies.md) and [Cargo, Bazel & CI](build-and-testing/cargo-and-bazel.md), then run `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` and `bazel run //:gazelle`.
- **Implementing or modifying a `LatticeSource`:** read [Standing Contracts](architecture/standing-contracts.md) and [Synchronization Primitives](concurrency/synchronization-primitives.md) (`SourceCell`, `DownstreamSlot`, `KeySlot`, `KeyPacing`).
- **Touching synchronization, `#[allow(clippy::disallowed_*)]`, or lifecycle state:** read [Lock Policy & HotScope](concurrency/lock-policy-and-hot-scope.md) and [Cells & Views](concurrency/cells-and-views.md).
- **Modifying device streams, markers, stage graphs, or CUDA memory:** read [`euhedral-graph`](crates/euhedral-graph/INDEX.md), [`euhedral-memory`](crates/euhedral-memory/INDEX.md), and [`euhedral-gpu`](crates/euhedral-gpu/INDEX.md), paying close attention to weak-pool teardown order and `DeferredCalls`.
- **Modifying async I/O or HTTP/1.1–HTTP/3:** read [`euhedral-io`](crates/euhedral-io/INDEX.md) and [`euhedral-net`](crates/euhedral-net/INDEX.md).
