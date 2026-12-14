# `euhedral-gpu` (Layer 6)

[`euhedral-gpu`](../../../../euhedral-gpu/src/lib.rs) sits at Layer 6 alongside `euhedral-io`, building on `euhedral-core`, `euhedral-graph`, `euhedral-memory`, `euhedral-data-structures`, and `euhedral-hashing` (plus optional `euhedral-hardware-utils` under feature `fake`, and sharing `euhedral-memory::cuda`'s single loaded `Driver` and primary-context `Device` under feature `cuda`). It provides backend-neutral traits (`Gpu`, `Stream`, `Lane`, `Module`, `Kernel`, `Sequence`, `Graph`, `RetireNotify`) where host workers never wait for the GPU, exclusivity comes from Rust's borrow checker (`&mut Stream`) or lock-free and atomic coordination (`Lane`, `SubmitGate`, `EventPool`, `SharedGraphCache`, `RetirePool`), and device faults surface as sticky values rather than panics or hung continuations.

For full architecture diagrams, synchronization inventories, and ownership contracts, see [`docs/euhedral-gpu/README.md`](../../../../docs/euhedral-gpu/README.md).

## Sub-pages

| Page | Coverage |
|---|---|
| [Streams, Shared Lanes & `EventPool`](streams-lanes-and-markers.md) | `Timeline` (`Sync`) vs. owned `Stream` (`Send + !Sync`, `&mut`) vs. shared `Lane` (`Send + Sync`, `&self`), `SubmitGate` shared/exclusive serialization and non-reentrancy, lock-free `EventPool` with reference-counted `EventPin`s, `Kept` vs. `GraphHold`, `SpanBook`, and `DeviceAttributes`. |
| [Retirement, Sticky Faults & Device Reopen](retirement-faults-and-reopen.md) | Callback-fed `RetirePool` (`LatticeSource`) with `complete`, `complete_gracefully`, and `on_complete`, exact-once retirement error contract, why `cuStreamAddCallback` is mandatory over `cuLaunchHostFunc`, sticky `Poison` and `LanePool::declare_dead`, and the primary-context teardown and reopen order. |
| [Modules, Graph Capture/Cache & `FakeGpu`](modules-graphs-and-fake.md) | Runtime NVRTC search and 128-bit `ModuleCache`, `Args` / `KernelOptions` / `occupancy` / `TexObject` / `TensorMap`, shadow-stream `Sequence` capture, unified `GraphCache` and `SharedGraphCache` with pluggable `EvictionPolicy` (`LruEviction`, `LfuEviction`), `SubmitGate` replay serialization, and `FakeGpu` / `FakeContext`. |
